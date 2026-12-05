module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Protasov, "Linearly ordered coarse
   spaces", arXiv:2110.01377 (v1), https://arxiv.org/abs/2110.01377. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_01377.Defs
public import Papers.arxiv_2110_01377.MaxLocallyConvex
public import PaperLib.Topology.Coarse.AsymptoticDimension

/-!
# Linearly Ordered Coarse Spaces: Asymptotic Dimension

This module formalizes, under standard Lean axioms, Section 3 of Igor Protasov,
*Linearly ordered coarse spaces* (`arXiv:2110.01377v1`), inside
`namespace Papers.arxiv_2110_01377`:

1. **`F`-bounded / `E`-disjoint partition formulation**: we define `IsRelBoundedFamily`,
   `IsRelBounded`, `IsRelDisjointFamily`, `IsRelDisjoint`, and `HasProtasovAsdimLE`, prove their
   equivalence with `CoarseSpace.HasScaleColoring`, and deduce `CoarseSpace.HasAsymptoticDimLE`
   and `CoarseSpace.asymptoticDim ≤ n`.
2. **Theorem 2 (`asdim X ∈ {0, 1}`)**: for every linearly ordered coarse space `(X, ℰ, ≤)`
   (`IsOrderCompatible X`), we construct the `E'`-component decomposition and parity-split
   order-convex shells `R z k` and `L z k` for a symmetric reflexive controlled entourage `E'`
   with convex balls, prove `(E' ○ E')`-boundedness and `E'`-disjointness of the two color
   families, and deduce `HasProtasovAsdimLE 1 X`, `HasAsymptoticDimLE 1 X`,
   `asymptoticDim X ≤ 1`, and `asymptoticDim X = 0 ∨ asymptoticDim X = 1`.
3. **Corollaries on `↓ℰ_≤` and `ℕ` (`ω`)**: we prove `asymptoticDim (ofBornology X) = 0`,
   `asymptoticDim (minLocallyConvexCoarse X) = 0` (`asdim(↓ℰ_≤) = 0`), the general lower-bound
   criterion on `ℕ` (`asymptoticDim_eq_one_of_step_controlled_of_isCompatibleBornology_cofinite`),
   and the exact evaluations `asymptoticDim (ofPseudoMetricSpace ℕ) = 1`,
   `asymptoticDim univLocallyFiniteCoarse = 1`, and
   `asymptoticDim (maxLocallyConvexCoarse ℕ) = 1` (`asdim(ω, ↑ℰ_≤) = 1`).

## Main declarations

- `IsRelBoundedFamily`, `IsRelBounded`, `IsRelDisjointFamily`, `IsRelDisjoint`,
  `HasProtasovAsdimLE`, `hasProtasovAsdimLE_iff_forall_hasScaleColoring`,
  `HasProtasovAsdimLE.hasAsymptoticDimLE`, `HasProtasovAsdimLE.asymptoticDim_le`.
- `hasProtasovAsdimLE_one_of_isOrderCompatible`, `hasAsymptoticDimLE_one_of_isOrderCompatible`,
  `asymptoticDim_le_one_of_isOrderCompatible`,
  `asymptoticDim_eq_zero_or_one_of_isOrderCompatible`.
- `asymptoticDim_ofBornology_eq_zero`, `asymptoticDim_minLocallyConvexCoarse_eq_zero`,
  `asymptoticDim_eq_one_of_step_controlled_of_isCompatibleBornology_cofinite`,
  `asymptoticDim_ofPseudoMetricSpace_nat`, `asymptoticDim_univLocallyFiniteCoarse`,
  `asymptoticDim_maxLocallyConvexCoarse_nat`.

## Source correspondence

- Section 3, `E`-bounded / `E`-disjoint covers (`main.tex`, lines 321–327):
  `IsRelBoundedFamily`, `IsRelBounded`, `IsRelDisjointFamily`, `IsRelDisjoint`,
  `HasProtasovAsdimLE`, `hasProtasovAsdimLE_iff_forall_hasScaleColoring`,
  `HasProtasovAsdimLE.hasAsymptoticDimLE`, `HasProtasovAsdimLE.asymptoticDim_le`.
- Section 3, Theorem 2 (`main.tex`, lines 332–382):
  `hasProtasovAsdimLE_one_of_isOrderCompatible`, `hasAsymptoticDimLE_one_of_isOrderCompatible`,
  `asymptoticDim_le_one_of_isOrderCompatible`,
  `asymptoticDim_eq_zero_or_one_of_isOrderCompatible`.
- Section 3, discrete corollary (`main.tex`, lines 385–386):
  `asymptoticDim_ofBornology_eq_zero`, `asymptoticDim_minLocallyConvexCoarse_eq_zero`.
- Section 3, universal locally finite coarse structure on `ω` (`ℕ`) and `asdim(ω, ↑ℰ_≤) = 1`
  (`main.tex`, lines 388–390):
  `asymptoticDim_eq_one_of_step_controlled_of_isCompatibleBornology_cofinite`,
  `asymptoticDim_ofPseudoMetricSpace_nat`, `asymptoticDim_univLocallyFiniteCoarse`,
  `asymptoticDim_maxLocallyConvexCoarse_nat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_01377

open CoarseSpace Set
open scoped SetRel

private lemma mem_image_singleton_iff {X : Type*} {E : SetRel X X} {x y : X} :
    y ∈ E.image {x} ↔ (x, y) ∈ E := by
  simp [SetRel.mem_image]

/-! ### 1. `F`-Bounded / `E`-Disjoint Partition Formulation -/

section ProtasovAsdim

/-- An indexed family `U : ι → Set X` is **`F`-bounded** if every member `U i` is contained in an
`F`-ball `F.image {x}` for some center `x : X`. -/
def IsRelBoundedFamily {X ι : Type*} (F : SetRel X X) (U : ι → Set X) : Prop :=
  ∀ i : ι, ∃ x : X, U i ⊆ F.image {x}

/-- Definitional unfolding of `IsRelBoundedFamily`. -/
theorem isRelBoundedFamily_def {X ι : Type*} (F : SetRel X X) (U : ι → Set X) :
    IsRelBoundedFamily F U ↔ ∀ i : ι, ∃ x : X, U i ⊆ F.image {x} :=
  .rfl

/-- Characterization of `IsRelBoundedFamily`. -/
@[simp, grind =] theorem isRelBoundedFamily_iff {X ι : Type*} {F : SetRel X X}
    {U : ι → Set X} :
    IsRelBoundedFamily F U ↔ ∀ i : ι, ∃ x : X, U i ⊆ F.image {x} :=
  .rfl

/-- A collection `𝒞 : Set (Set X)` is **`F`-bounded** if every `A ∈ 𝒞` lies in some `F`-ball
`F.image {x}`. -/
def IsRelBounded {X : Type*} (F : SetRel X X) (𝒞 : Set (Set X)) : Prop :=
  ∀ A ∈ 𝒞, ∃ x : X, A ⊆ F.image {x}

/-- Definitional unfolding of `IsRelBounded`. -/
theorem isRelBounded_def {X : Type*} (F : SetRel X X) (𝒞 : Set (Set X)) :
    IsRelBounded F 𝒞 ↔ ∀ A ∈ 𝒞, ∃ x : X, A ⊆ F.image {x} :=
  .rfl

/-- Characterization of `IsRelBounded`. -/
@[simp, grind =] theorem isRelBounded_iff {X : Type*} {F : SetRel X X} {𝒞 : Set (Set X)} :
    IsRelBounded F 𝒞 ↔ ∀ A ∈ 𝒞, ∃ x : X, A ⊆ F.image {x} :=
  .rfl

/-- `IsRelBounded F 𝒞` holds if and only if `Subtype.val : 𝒞 → Set X` is `F`-bounded. -/
theorem isRelBounded_iff_isRelBoundedFamily {X : Type*} {F : SetRel X X} {𝒞 : Set (Set X)} :
    IsRelBounded F 𝒞 ↔ IsRelBoundedFamily F (Subtype.val : 𝒞 → Set X) :=
  ⟨fun h A ↦ h A.1 A.2, fun h A hA ↦ h ⟨A, hA⟩⟩

/-- Every `F`-bounded indexed family with `F` controlled is uniformly controlled-bounded. -/
theorem IsRelBoundedFamily.isUniformlyBoundedFamily {X ι : Type*} [CoarseSpace X]
    {F : SetRel X X} {U : ι → Set X} (hF : IsControlled F) (hU : IsRelBoundedFamily F U) :
    IsUniformlyBoundedFamily U := by
  refine (hF.inv.comp hF).mono (iUnion_subset fun i p ⟨hp₁, hp₂⟩ ↦ ?_)
  obtain ⟨x, hx⟩ := hU i
  have h1 : (x, p.1) ∈ F := (mem_image_singleton_iff (E := F)).mp (hx hp₁)
  have h2 : (x, p.2) ∈ F := (mem_image_singleton_iff (E := F)).mp (hx hp₂)
  exact ⟨x, SetRel.mem_inv.mpr h1, h2⟩

/-- Every `F`-bounded collection with `F` controlled is uniformly controlled-bounded. -/
theorem IsRelBounded.isUniformlyBoundedFamily {X : Type*} [CoarseSpace X] {F : SetRel X X}
    {𝒞 : Set (Set X)} (hF : IsControlled F) (h𝒞 : IsRelBounded F 𝒞) :
    IsUniformlyBoundedFamily (Subtype.val : 𝒞 → Set X) :=
  (isRelBounded_iff_isRelBoundedFamily.mp h𝒞).isUniformlyBoundedFamily hF

/-- An indexed family `U : ι → Set X` is **`E`-disjoint** if `E.image (U i) ∩ U j = ∅` for all
distinct indices `i ≠ j`. -/
def IsRelDisjointFamily {X ι : Type*} (E : SetRel X X) (U : ι → Set X) : Prop :=
  Pairwise fun i j ↦ E.image (U i) ∩ U j = ∅

/-- Definitional unfolding of `IsRelDisjointFamily`. -/
theorem isRelDisjointFamily_def {X ι : Type*} (E : SetRel X X) (U : ι → Set X) :
    IsRelDisjointFamily E U ↔ Pairwise fun i j ↦ E.image (U i) ∩ U j = ∅ :=
  .rfl

/-- Pointwise characterization of `IsRelDisjointFamily`. -/
theorem isRelDisjointFamily_iff {X ι : Type*} {E : SetRel X X} {U : ι → Set X} :
    IsRelDisjointFamily E U ↔ ∀ ⦃i j : ι⦄, i ≠ j → E.image (U i) ∩ U j = ∅ :=
  Iff.rfl

/-- Equivalence between `IsRelDisjointFamily E U` and `CoarseSpace.IsScaleDisjoint E U`. -/
theorem isRelDisjointFamily_iff_isScaleDisjoint {X ι : Type*} {E : SetRel X X}
    {U : ι → Set X} :
    IsRelDisjointFamily E U ↔ IsScaleDisjoint E U := by
  refine ⟨fun h ↦ isScaleDisjoint_iff.mpr fun i j x y hij hx hy hxy ↦ ?_,
    fun h i j hij ↦ eq_empty_iff_forall_notMem.mpr fun y ⟨⟨x, hx, hxy⟩, hy⟩ ↦ ?_⟩
  · have hemp : E.image (U i) ∩ U j = ∅ := h hij
    rw [eq_empty_iff_forall_notMem] at hemp
    exact hemp y ⟨⟨x, hx, hxy⟩, hy⟩
  · exact isScaleDisjoint_iff.mp h hij hx hy hxy

/-- A collection `𝒞 : Set (Set X)` is **`E`-disjoint** if `E.image A ∩ B = ∅` for all distinct
`A, B ∈ 𝒞`. -/
def IsRelDisjoint {X : Type*} (E : SetRel X X) (𝒞 : Set (Set X)) : Prop :=
  ∀ ⦃A : Set X⦄, A ∈ 𝒞 → ∀ ⦃B : Set X⦄, B ∈ 𝒞 → A ≠ B → E.image A ∩ B = ∅

/-- Definitional unfolding of `IsRelDisjoint`. -/
theorem isRelDisjoint_def {X : Type*} (E : SetRel X X) (𝒞 : Set (Set X)) :
    IsRelDisjoint E 𝒞 ↔
      ∀ ⦃A : Set X⦄, A ∈ 𝒞 → ∀ ⦃B : Set X⦄, B ∈ 𝒞 → A ≠ B → E.image A ∩ B = ∅ :=
  .rfl

/-- `IsRelDisjoint E 𝒞` holds if and only if `Subtype.val : 𝒞 → Set X` is `E`-disjoint. -/
theorem isRelDisjoint_iff_isRelDisjointFamily {X : Type*} {E : SetRel X X} {𝒞 : Set (Set X)} :
    IsRelDisjoint E 𝒞 ↔ IsRelDisjointFamily E (Subtype.val : 𝒞 → Set X) :=
  ⟨fun h a b hab ↦ h a.2 b.2 (Subtype.coe_ne_coe.mpr hab),
    fun h A hA B hB hAB ↦
      h (show (⟨A, hA⟩ : 𝒞) ≠ ⟨B, hB⟩ from fun heq ↦ hAB (congrArg Subtype.val heq))⟩

/-- Equivalence between `IsRelDisjoint E 𝒞` and `CoarseSpace.IsScaleDisjoint E` on `𝒞`. -/
theorem isRelDisjoint_iff_isScaleDisjoint {X : Type*} {E : SetRel X X} {𝒞 : Set (Set X)} :
    IsRelDisjoint E 𝒞 ↔ IsScaleDisjoint E (Subtype.val : 𝒞 → Set X) :=
  isRelDisjoint_iff_isRelDisjointFamily.trans isRelDisjointFamily_iff_isScaleDisjoint

/-- Antitonicity of `IsRelDisjoint` in the relation `E`. -/
theorem IsRelDisjoint.anti_rel {X : Type*} {E₁ E₂ : SetRel X X} {𝒞 : Set (Set X)}
    (h : IsRelDisjoint E₂ 𝒞) (hE : E₁ ⊆ E₂) : IsRelDisjoint E₁ 𝒞 :=
  fun _ hA _ hB hAB ↦
    eq_empty_iff_forall_notMem.mpr fun y ⟨⟨x, hx, hxy⟩, hy⟩ ↦
      (eq_empty_iff_forall_notMem.mp (h hA hB hAB)) y ⟨⟨x, hx, hE hxy⟩, hy⟩

/-- Passage from an `E`-disjoint indexed family `U` to `IsRelDisjoint E (Set.range U)`. -/
theorem IsRelDisjointFamily.range {X ι : Type*} {E : SetRel X X} {U : ι → Set X}
    (h : IsRelDisjointFamily E U) : IsRelDisjoint E (Set.range U) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  exact h fun hij ↦ hne (congrArg U hij)

/-- Partition formulation of `asdim(X, ℰ) ≤ n`: for every controlled entourage `E`, there exist a
controlled entourage `F` and `n + 1` collections `C : Fin (n + 1) → Set (Set X)` covering `X` such
that each `C c` is `F`-bounded and `E`-disjoint. -/
def HasProtasovAsdimLE (n : ℕ) (X : Type*) [CoarseSpace X] : Prop :=
  ∀ ⦃E : SetRel X X⦄, IsControlled E →
    ∃ F : SetRel X X, IsControlled F ∧
      ∃ C : Fin (n + 1) → Set (Set X),
        (∀ c, IsRelBounded F (C c)) ∧
        (∀ c, IsRelDisjoint E (C c)) ∧
        Set.univ ⊆ ⋃ (c : Fin (n + 1)) (s : C c), (s : Set X)

/-- Definitional unfolding of `HasProtasovAsdimLE`. -/
theorem hasProtasovAsdimLE_def (n : ℕ) (X : Type*) [CoarseSpace X] :
    HasProtasovAsdimLE n X ↔
      ∀ ⦃E : SetRel X X⦄, IsControlled E →
        ∃ F : SetRel X X, IsControlled F ∧
          ∃ C : Fin (n + 1) → Set (Set X),
            (∀ c, IsRelBounded F (C c)) ∧
            (∀ c, IsRelDisjoint E (C c)) ∧
            Set.univ ⊆ ⋃ (c : Fin (n + 1)) (s : C c), (s : Set X) :=
  .rfl

/-- The `F`-bounded / `E`-disjoint partition condition `HasProtasovAsdimLE n X` holds if and only
if `Set.univ` admits a scale `(n + 1)`-coloring at every controlled scale `E`. -/
theorem hasProtasovAsdimLE_iff_forall_hasScaleColoring (n : ℕ) (X : Type*) [CoarseSpace X] :
    HasProtasovAsdimLE n X ↔
      ∀ E : SetRel X X, IsControlled E → HasScaleColoring E n (Set.univ : Set X) := by
  refine ⟨fun h E hE ↦ ?_, fun h E hE ↦ ?_⟩
  · obtain ⟨F, hF, C, hBdd, hDisj, hCov⟩ := h hE
    exact ⟨C, fun c ↦ (hBdd c).isUniformlyBoundedFamily hF,
      fun c ↦ isRelDisjoint_iff_isScaleDisjoint.mp (hDisj c), hCov⟩
  · obtain ⟨C, hBdd, hDisj, hCov⟩ := h E hE
    let C' : Fin (n + 1) → Set (Set X) := fun c ↦ {s ∈ C c | s.Nonempty}
    let F : SetRel X X := ⋃ c : Fin (n + 1), ⋃ s : C c, (s : Set X) ×ˢ (s : Set X)
    have hF : IsControlled F := IsControlled.iUnion_finite hBdd
    refine ⟨F, hF, C', fun c s hs ↦ ?_, fun c A hA B hB hAB ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨hsC, x, hx⟩ := hs
      refine ⟨x, fun y hy ↦ mem_image_singleton_iff.mpr ?_⟩
      exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨⟨s, hsC⟩, hx, hy⟩⟩
    · exact (isRelDisjoint_iff_isScaleDisjoint.mpr (hDisj c)) hA.1 hB.1 hAB
    · rcases mem_iUnion₂.mp (hCov hx) with ⟨c, s, hxs⟩
      exact mem_iUnion₂.mpr ⟨c, ⟨s.1, s.2, x, hxs⟩, hxs⟩

/-- `HasProtasovAsdimLE n X` implies `CoarseSpace.HasAsymptoticDimLE n X`. -/
theorem HasProtasovAsdimLE.hasAsymptoticDimLE {n : ℕ} {X : Type*} [CoarseSpace X]
    (h : HasProtasovAsdimLE n X) : HasAsymptoticDimLE n X :=
  hasAsymptoticDimLE_of_forall_hasScaleColoring
    ((hasProtasovAsdimLE_iff_forall_hasScaleColoring n X).mp h)

/-- `HasProtasovAsdimLE n X` implies `asymptoticDim X ≤ n`. -/
theorem HasProtasovAsdimLE.asymptoticDim_le {n : ℕ} {X : Type*} [CoarseSpace X]
    (h : HasProtasovAsdimLE n X) : asymptoticDim X ≤ (n : WithTop ℕ) :=
  asymptoticDim_le_natCast_iff.mpr h.hasAsymptoticDimLE

end ProtasovAsdim

/-! ### 2. Asymptotic Dimension Bound `asdim(X, ℰ) ∈ {0, 1}` -/

section Theorem2

private def protasovCompRel {X : Type*} (E' : SetRel X X) (x y : X) : Prop :=
  ∃ k : ℕ, (x, y) ∈ relPow E' k

private def protasovCompSetoid {X : Type*} (E' : SetRel X X)
    (hSymm : E'.IsSymm) : Setoid X where
  r := protasovCompRel E'
  iseqv :=
    ⟨fun x ↦ ⟨0, by rw [relPow_zero]; rfl⟩,
     fun {x y} ⟨k, hk⟩ ↦ ⟨k, by
       have hinv : (y, x) ∈ (relPow E' k).inv := SetRel.mem_inv.mpr hk
       rwa [@relPow_inv_of_isSymm X E' hSymm k] at hinv⟩,
     fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, (relPow_add E' k₁ k₂).symm ▸ ⟨_, hk₁, hk₂⟩⟩⟩

private def protasovCompBall {X : Type*} (E' : SetRel X X) (z : X) : Set X :=
  ⋃ k : ℕ, (relPow E' k).image {z}

private def protasovRightShell {X : Type*} [LinearOrder X] (E' : SetRel X X) (z : X)
    (k : ℕ) : Set X :=
  ((relPow E' (k + 2)).image {z} \ (relPow E' (k + 1)).image {z}) ∩ {y : X | z ≤ y}

private def protasovLeftShell {X : Type*} [LinearOrder X] (E' : SetRel X X) (z : X)
    (k : ℕ) : Set X :=
  ((relPow E' (k + 2)).image {z} \ (relPow E' (k + 1)).image {z}) ∩ {y : X | y < z}

private lemma image_ordConnected_of_ordConnected {X : Type*} [LinearOrder X] {E' : SetRel X X}
    (hRefl : E'.IsRefl) (hOrd : ∀ x : X, (E'.image {x}).OrdConnected) {S : Set X}
    (hS : S.OrdConnected) : (E'.image S).OrdConnected := by
  refine ⟨fun a ha b hb w hw ↦ ?_⟩
  rcases ha with ⟨u, huS, hua⟩
  rcases hb with ⟨v, hvS, hvb⟩
  by_cases hwu : w ∈ E'.image {u}
  · exact ⟨u, huS, mem_image_singleton_iff.mp hwu⟩
  · by_cases hwv : w ∈ E'.image {v}
    · exact ⟨v, hvS, mem_image_singleton_iff.mp hwv⟩
    · have huw : u < w := by
        by_contra! hle
        exact hwu ((hOrd u).out (mem_image_singleton_iff.mpr hua)
          (mem_image_singleton_iff.mpr (hRefl.refl u)) ⟨hw.1, hle⟩)
      have hwv_lt : w < v := by
        by_contra! hle
        exact hwv ((hOrd v).out (mem_image_singleton_iff.mpr (hRefl.refl v))
          (mem_image_singleton_iff.mpr hvb) ⟨hle, hw.2⟩)
      exact ⟨w, hS.out huS hvS ⟨huw.le, hwv_lt.le⟩, hRefl.refl w⟩

private lemma relPow_image_ordConnected {X : Type*} [LinearOrder X] {E' : SetRel X X}
    (hRefl : E'.IsRefl) (hOrd : ∀ x : X, (E'.image {x}).OrdConnected) (k : ℕ) (z : X) :
    ((relPow E' k).image {z}).OrdConnected := by
  induction k with
  | zero => rw [relPow_zero, SetRel.image_id]; exact Set.ordConnected_singleton
  | succ k ih =>
    rw [relPow_succ, SetRel.image_comp]; exact image_ordConnected_of_ordConnected hRefl hOrd ih

private lemma relPow_mono_nat {X : Type*} {E' : SetRel X X} (hRefl : E'.IsRefl)
    {m n : ℕ} (hmn : m ≤ n) : relPow E' m ⊆ relPow E' n := by
  induction hmn with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans fun ⟨_, y⟩ hxy ↦ ⟨y, hxy, hRefl.refl y⟩

private lemma self_mem_relPow_image {X : Type*} {E' : SetRel X X} (hRefl : E'.IsRefl)
    (k : ℕ) (z : X) : z ∈ (relPow E' k).image {z} :=
  mem_image_singleton_iff.mpr ((@isRefl_relPow X E' hRefl k).refl z)

private lemma protasovRightShell_lt_succ {X : Type*} [LinearOrder X] {E' : SetRel X X}
    (hRefl : E'.IsRefl) (hOrd : ∀ x : X, (E'.image {x}).OrdConnected) (z : X) (m : ℕ)
    {a b : X} (ha : a ∈ protasovRightShell E' z m)
    (hb : b ∈ protasovRightShell E' z (m + 1)) : a < b := by
  by_contra! hba
  exact hb.1.2 ((relPow_image_ordConnected hRefl hOrd (m + 2) z).out
    (self_mem_relPow_image hRefl (m + 2) z) ha.1.1 ⟨hb.2, hba⟩)

private lemma protasovLeftShell_succ_lt {X : Type*} [LinearOrder X] {E' : SetRel X X}
    (hRefl : E'.IsRefl) (hOrd : ∀ x : X, (E'.image {x}).OrdConnected) (z : X) (m : ℕ)
    {a b : X} (ha : a ∈ protasovLeftShell E' z m)
    (hb : b ∈ protasovLeftShell E' z (m + 1)) : b < a := by
  by_contra! hab
  exact hb.1.2 ((relPow_image_ordConnected hRefl hOrd (m + 2) z).out
    ha.1.1 (self_mem_relPow_image hRefl (m + 2) z) ⟨hab, hb.2.le⟩)

private lemma protasovRightShell_pred_step {X : Type*} [LinearOrder X] {E' : SetRel X X}
    (hRefl : E'.IsRefl) (hSymm : E'.IsSymm) (hOrd : ∀ x : X, (E'.image {x}).OrdConnected)
    (z : X) (m : ℕ) {u : X} (hu : u ∈ protasovRightShell E' z (m + 1)) :
    ∃ t ∈ protasovRightShell E' z m, (t, u) ∈ E' := by
  obtain ⟨t, htz, htu⟩ := mem_image_singleton_iff.mp hu.1.1
  refine ⟨t, ⟨⟨mem_image_singleton_iff.mpr htz, fun ht1 ↦ hu.1.2 ?_⟩, ?_⟩, htu⟩
  · exact mem_image_singleton_iff.mpr ⟨t, mem_image_singleton_iff.mp ht1, htu⟩
  · change z ≤ t
    by_contra! htz_lt
    have hzu : z < u := lt_of_le_of_ne hu.2 fun hEq ↦
      hu.1.2 (hEq ▸ self_mem_relPow_image hRefl (m + 2) z)
    have hzu_mem : z ∈ E'.image {u} := (hOrd u).out
      (mem_image_singleton_iff.mpr (hSymm.symm t u htu))
      (mem_image_singleton_iff.mpr (hRefl.refl u)) ⟨htz_lt.le, hzu.le⟩
    have huz : u ∈ (relPow E' 1).image {z} := by
      rw [relPow_one]
      exact mem_image_singleton_iff.mpr (hSymm.symm u z (mem_image_singleton_iff.mp hzu_mem))
    exact hu.1.2 (SetRel.image_subset_image_left (relPow_mono_nat hRefl (by omega)) huz)

private lemma protasovLeftShell_pred_step {X : Type*} [LinearOrder X] {E' : SetRel X X}
    (hRefl : E'.IsRefl) (hSymm : E'.IsSymm) (hOrd : ∀ x : X, (E'.image {x}).OrdConnected)
    (z : X) (m : ℕ) {u : X} (hu : u ∈ protasovLeftShell E' z (m + 1)) :
    ∃ t ∈ protasovLeftShell E' z m, (t, u) ∈ E' := by
  obtain ⟨t, htz, htu⟩ := mem_image_singleton_iff.mp hu.1.1
  refine ⟨t, ⟨⟨mem_image_singleton_iff.mpr htz, fun ht1 ↦ hu.1.2 ?_⟩, ?_⟩, htu⟩
  · exact mem_image_singleton_iff.mpr ⟨t, mem_image_singleton_iff.mp ht1, htu⟩
  · change t < z
    by_contra! hzt
    have hzu_mem : z ∈ E'.image {u} := (hOrd u).out
      (mem_image_singleton_iff.mpr (hRefl.refl u))
      (mem_image_singleton_iff.mpr (hSymm.symm t u htu)) ⟨LT.lt.le hu.2, hzt⟩
    have huz : u ∈ (relPow E' 1).image {z} := by
      rw [relPow_one]
      exact mem_image_singleton_iff.mpr (hSymm.symm u z (mem_image_singleton_iff.mp hzu_mem))
    exact hu.1.2 (SetRel.image_subset_image_left (relPow_mono_nat hRefl (by omega)) huz)

private lemma protasovRightShell_bounded {X : Type*} [LinearOrder X] {E' : SetRel X X}
    (hRefl : E'.IsRefl) (hSymm : E'.IsSymm) (hOrd : ∀ x : X, (E'.image {x}).OrdConnected)
    (z : X) (k : ℕ) :
    ∃ y : X, protasovRightShell E' z k ⊆ (E' ○ E').image {y} := by
  cases k with
  | zero =>
    refine ⟨z, fun u hu ↦ ?_⟩
    have hu2 := hu.1.1
    rw [show 0 + 2 = 2 from rfl, relPow_succ, relPow_one] at hu2
    exact hu2
  | succ m =>
    rcases (protasovRightShell E' z (m + 1)).eq_empty_or_nonempty with hemp | ⟨w₀, hw₀⟩
    · exact ⟨z, hemp ▸ empty_subset _⟩
    · obtain ⟨y, hy, hyw₀⟩ := protasovRightShell_pred_step hRefl hSymm hOrd z m hw₀
      refine ⟨y, fun u hu ↦ ?_⟩
      obtain ⟨t, ht, htu⟩ := protasovRightShell_pred_step hRefl hSymm hOrd z m hu
      have hyt : (y, t) ∈ E' := by
        rcases le_total y t with hyt_le | hty_lt
        · exact mem_image_singleton_iff.mp ((hOrd y).out
            (mem_image_singleton_iff.mpr (hRefl.refl y))
            (mem_image_singleton_iff.mpr hyw₀)
            ⟨hyt_le, (protasovRightShell_lt_succ hRefl hOrd z m ht hw₀).le⟩)
        · have hy_mem : y ∈ E'.image {t} := (hOrd t).out
            (mem_image_singleton_iff.mpr (hRefl.refl t))
            (mem_image_singleton_iff.mpr htu)
            ⟨hty_lt, (protasovRightShell_lt_succ hRefl hOrd z m hy hu).le⟩
          exact hSymm.symm t y (mem_image_singleton_iff.mp hy_mem)
      exact mem_image_singleton_iff.mpr ⟨t, hyt, htu⟩

private lemma protasovLeftShell_bounded {X : Type*} [LinearOrder X] {E' : SetRel X X}
    (hRefl : E'.IsRefl) (hSymm : E'.IsSymm) (hOrd : ∀ x : X, (E'.image {x}).OrdConnected)
    (z : X) (k : ℕ) :
    ∃ y : X, protasovLeftShell E' z k ⊆ (E' ○ E').image {y} := by
  cases k with
  | zero =>
    refine ⟨z, fun u hu ↦ ?_⟩
    have hu2 := hu.1.1
    rw [show 0 + 2 = 2 from rfl, relPow_succ, relPow_one] at hu2
    exact hu2
  | succ m =>
    rcases (protasovLeftShell E' z (m + 1)).eq_empty_or_nonempty with hemp | ⟨w₀, hw₀⟩
    · exact ⟨z, hemp ▸ empty_subset _⟩
    · obtain ⟨y, hy, hyw₀⟩ := protasovLeftShell_pred_step hRefl hSymm hOrd z m hw₀
      refine ⟨y, fun u hu ↦ ?_⟩
      obtain ⟨t, ht, htu⟩ := protasovLeftShell_pred_step hRefl hSymm hOrd z m hu
      have hyt : (y, t) ∈ E' := by
        rcases le_total t y with hty_le | hyt_lt
        · exact mem_image_singleton_iff.mp ((hOrd y).out
            (mem_image_singleton_iff.mpr hyw₀)
            (mem_image_singleton_iff.mpr (hRefl.refl y))
            ⟨(protasovLeftShell_succ_lt hRefl hOrd z m ht hw₀).le, hty_le⟩)
        · have hy_mem : y ∈ E'.image {t} := (hOrd t).out
            (mem_image_singleton_iff.mpr htu)
            (mem_image_singleton_iff.mpr (hRefl.refl t))
            ⟨(protasovLeftShell_succ_lt hRefl hOrd z m hy hu).le, hyt_lt⟩
          exact hSymm.symm t y (mem_image_singleton_iff.mp hy_mem)
      exact mem_image_singleton_iff.mpr ⟨t, hyt, htu⟩

private lemma disjoint_rightShell_leftShell {X : Type*} [LinearOrder X] {E' : SetRel X X}
    (hRefl : E'.IsRefl) (hSymm : E'.IsSymm) (hOrd : ∀ x : X, (E'.image {x}).OrdConnected)
    (z : X) (i j : ℕ) :
    E'.image (protasovRightShell E' z i) ∩ protasovLeftShell E' z j = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun w ⟨⟨y, hy, hyw⟩, hw⟩ ↦ ?_
  have hz_mem : z ∈ E'.image {y} := (hOrd y).out
    (mem_image_singleton_iff.mpr hyw) (mem_image_singleton_iff.mpr (hRefl.refl y))
    ⟨hw.2.le, hy.2⟩
  have hy_ball : y ∈ (relPow E' 1).image {z} := by
    rw [relPow_one]
    exact mem_image_singleton_iff.mpr (hSymm.symm y z (mem_image_singleton_iff.mp hz_mem))
  exact hy.1.2 (SetRel.image_subset_image_left (relPow_mono_nat hRefl (by omega)) hy_ball)

private lemma disjoint_leftShell_rightShell {X : Type*} [LinearOrder X] {E' : SetRel X X}
    (hRefl : E'.IsRefl) (hSymm : E'.IsSymm) (hOrd : ∀ x : X, (E'.image {x}).OrdConnected)
    (z : X) (i j : ℕ) :
    E'.image (protasovLeftShell E' z i) ∩ protasovRightShell E' z j = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun w ⟨⟨y, hy, hyw⟩, hw⟩ ↦
    (eq_empty_iff_forall_notMem.mp (disjoint_rightShell_leftShell hRefl hSymm hOrd z j i)) y
      ⟨⟨w, hw, hSymm.symm y w hyw⟩, hy⟩

private lemma disjoint_annulus_annulus {X : Type*} {E' : SetRel X X}
    (hRefl : E'.IsRefl) (hSymm : E'.IsSymm) (z : X) {i j : ℕ}
    (hgap : 1 < Int.natAbs ((i : ℤ) - j)) {A B : Set X}
    (hA : A ⊆ (relPow E' (i + 2)).image {z} \ (relPow E' (i + 1)).image {z})
    (hB : B ⊆ (relPow E' (j + 2)).image {z} \ (relPow E' (j + 1)).image {z}) :
    E'.image A ∩ B = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun w ⟨⟨y, hy, hyw⟩, hw⟩ ↦ ?_
  rcases (by omega : i + 2 ≤ j ∨ j + 2 ≤ i) with hij | hji
  · have hw_mem : w ∈ (relPow E' (i + 3)).image {z} :=
      mem_image_singleton_iff.mpr ⟨y, mem_image_singleton_iff.mp (hA hy).1, hyw⟩
    exact (hB hw).2 (SetRel.image_subset_image_left (relPow_mono_nat hRefl (by omega)) hw_mem)
  · have hy_mem : y ∈ (relPow E' (j + 3)).image {z} :=
      mem_image_singleton_iff.mpr ⟨w, mem_image_singleton_iff.mp (hB hw).1, hSymm.symm y w hyw⟩
    exact (hA hy).2 (SetRel.image_subset_image_left (relPow_mono_nat hRefl (by omega)) hy_mem)

private lemma disjoint_ball_shell_odd {X : Type*} {E' : SetRel X X}
    (hRefl : E'.IsRefl) (hSymm : E'.IsSymm) (z : X) (k : ℕ) {S : Set X}
    (hS : S ⊆ (relPow E' (2 * k + 3)).image {z} \ (relPow E' (2 * k + 2)).image {z}) :
    E'.image (E'.image {z}) ∩ S = ∅ ∧ E'.image S ∩ E'.image {z} = ∅ := by
  have h2 : E'.image (E'.image {z}) ⊆ (relPow E' (2 * k + 2)).image {z} := by
    intro w ⟨u, hu, huw⟩
    have hw2 : w ∈ (relPow E' 2).image {z} := by
      rw [relPow_succ, relPow_one]
      exact mem_image_singleton_iff.mpr ⟨u, mem_image_singleton_iff.mp hu, huw⟩
    exact SetRel.image_subset_image_left (relPow_mono_nat hRefl (by omega)) hw2
  refine ⟨eq_empty_iff_forall_notMem.mpr fun w ⟨hw1, hw2⟩ ↦ (hS hw2).2 (h2 hw1),
    eq_empty_iff_forall_notMem.mpr fun u ⟨⟨w, hw, hwu⟩, hu⟩ ↦ ?_⟩
  exact (hS hw).2 (h2 ⟨u, hu, hSymm.symm w u hwu⟩)

private lemma disjoint_compBall_of_ne {X : Type*} {E' : SetRel X X}
    (hSymm : E'.IsSymm) {q₁ q₂ : Quotient (protasovCompSetoid E' hSymm)} (hne : q₁ ≠ q₂) :
    E'.image (protasovCompBall E' q₁.out) ∩ protasovCompBall E' q₂.out = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun w ⟨⟨u, hu, huw⟩, hw⟩ ↦ hne ?_
  rcases mem_iUnion.mp hu with ⟨k₁, hk₁⟩
  rcases mem_iUnion.mp hw with ⟨k₂, hk₂⟩
  have h1 : (q₁.out, w) ∈ relPow E' (k₁ + 1) := ⟨u, mem_image_singleton_iff.mp hk₁, huw⟩
  have h2 : (w, q₂.out) ∈ relPow E' k₂ := by
    have hinv : (w, q₂.out) ∈ (relPow E' k₂).inv :=
      SetRel.mem_inv.mpr (mem_image_singleton_iff.mp hk₂)
    rwa [@relPow_inv_of_isSymm X E' hSymm k₂] at hinv
  have hrel : protasovCompRel E' q₁.out q₂.out :=
    ⟨k₁ + 1 + k₂, (relPow_add E' (k₁ + 1) k₂).symm ▸ ⟨w, h1, h2⟩⟩
  rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
  exact Quotient.sound hrel

private lemma disjoint_of_subset_compBall {X : Type*} {E' : SetRel X X}
    (hSymm : E'.IsSymm) {q₁ q₂ : Quotient (protasovCompSetoid E' hSymm)} (hne : q₁ ≠ q₂)
    {A B : Set X} (hA : A ⊆ protasovCompBall E' q₁.out)
    (hB : B ⊆ protasovCompBall E' q₂.out) :
    E'.image A ∩ B = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun w ⟨⟨u, hu, huw⟩, hw⟩ ↦
    (eq_empty_iff_forall_notMem.mp (disjoint_compBall_of_ne hSymm hne)) w
      ⟨⟨u, hA hu, huw⟩, hB hw⟩

private lemma rightShell_subset_compBall {X : Type*} [LinearOrder X] (E' : SetRel X X)
    (z : X) (k : ℕ) : protasovRightShell E' z k ⊆ protasovCompBall E' z :=
  fun _ hx ↦ mem_iUnion.mpr ⟨k + 2, hx.1.1⟩

private lemma leftShell_subset_compBall {X : Type*} [LinearOrder X] (E' : SetRel X X)
    (z : X) (k : ℕ) : protasovLeftShell E' z k ⊆ protasovCompBall E' z :=
  fun _ hx ↦ mem_iUnion.mpr ⟨k + 2, hx.1.1⟩

private lemma ball_subset_compBall {X : Type*} (E' : SetRel X X) (z : X) :
    E'.image {z} ⊆ protasovCompBall E' z :=
  fun _ hx ↦ mem_iUnion.mpr ⟨1, (relPow_one E').symm ▸ hx⟩

private lemma rightShell_subset_annulus {X : Type*} [LinearOrder X] (E' : SetRel X X) (z : X)
    (k : ℕ) :
    protasovRightShell E' z k ⊆
      (relPow E' (k + 2)).image {z} \ (relPow E' (k + 1)).image {z} :=
  fun _ hx ↦ hx.1

private lemma leftShell_subset_annulus {X : Type*} [LinearOrder X] (E' : SetRel X X) (z : X)
    (k : ℕ) :
    protasovLeftShell E' z k ⊆
      (relPow E' (k + 2)).image {z} \ (relPow E' (k + 1)).image {z} :=
  fun _ hx ↦ hx.1

/-- Every linearly ordered coarse space satisfies `HasProtasovAsdimLE 1 X`. -/
theorem hasProtasovAsdimLE_one_of_isOrderCompatible {X : Type*} [CoarseSpace X] [LinearOrder X]
    [IsOrderCompatible X] : HasProtasovAsdimLE 1 X := by
  classical
  intro E hE
  obtain ⟨E', hE'_ctrl, hEE', hRefl, hSymm, hOrd⟩ :=
    IsOrderCompatible.exists_symm_refl_ordConnected hE
  let Q := Quotient (protasovCompSetoid E' hSymm)
  let U0 : Q ⊕ (Q × ℕ) ⊕ (Q × ℕ) → Set X := fun
    | Sum.inl q => E'.image {q.out}
    | Sum.inr (Sum.inl (q, k)) => protasovRightShell E' q.out (2 * k + 1)
    | Sum.inr (Sum.inr (q, k)) => protasovLeftShell E' q.out (2 * k + 1)
  let U1 : (Q × ℕ) ⊕ (Q × ℕ) → Set X := fun
    | Sum.inl (q, k) => protasovRightShell E' q.out (2 * k)
    | Sum.inr (q, k) => protasovLeftShell E' q.out (2 * k)
  let C : Fin 2 → Set (Set X) := fun c ↦ if c = 0 then Set.range U0 else Set.range U1
  have hDisj0 : IsRelDisjointFamily E' U0 := by
    intro i j hij
    rcases i with a | ⟨a, k₁⟩ | ⟨a, k₁⟩ <;> rcases j with b | ⟨b, k₂⟩ | ⟨b, k₂⟩
    · exact disjoint_of_subset_compBall hSymm (fun h ↦ hij (congrArg Sum.inl h))
        (ball_subset_compBall E' a.out) (ball_subset_compBall E' b.out)
    · by_cases hab : a = b
      · subst hab
        exact (disjoint_ball_shell_odd hRefl hSymm a.out k₂
          (rightShell_subset_annulus E' a.out (2 * k₂ + 1))).1
      · exact disjoint_of_subset_compBall hSymm hab
          (ball_subset_compBall E' a.out) (rightShell_subset_compBall E' b.out _)
    · by_cases hab : a = b
      · subst hab
        exact (disjoint_ball_shell_odd hRefl hSymm a.out k₂
          (leftShell_subset_annulus E' a.out (2 * k₂ + 1))).1
      · exact disjoint_of_subset_compBall hSymm hab
          (ball_subset_compBall E' a.out) (leftShell_subset_compBall E' b.out _)
    · by_cases hab : a = b
      · subst hab
        exact (disjoint_ball_shell_odd hRefl hSymm a.out k₁
          (rightShell_subset_annulus E' a.out (2 * k₁ + 1))).2
      · exact disjoint_of_subset_compBall hSymm hab
          (rightShell_subset_compBall E' a.out _) (ball_subset_compBall E' b.out)
    · by_cases hab : a = b
      · subst hab
        have hk : k₁ ≠ k₂ := fun h ↦ hij (by subst h; rfl)
        exact disjoint_annulus_annulus hRefl hSymm a.out (by omega)
          (rightShell_subset_annulus E' a.out (2 * k₁ + 1))
          (rightShell_subset_annulus E' a.out (2 * k₂ + 1))
      · exact disjoint_of_subset_compBall hSymm hab
          (rightShell_subset_compBall E' a.out _) (rightShell_subset_compBall E' b.out _)
    · by_cases hab : a = b
      · subst hab; exact disjoint_rightShell_leftShell hRefl hSymm hOrd a.out _ _
      · exact disjoint_of_subset_compBall hSymm hab
          (rightShell_subset_compBall E' a.out _) (leftShell_subset_compBall E' b.out _)
    · by_cases hab : a = b
      · subst hab
        exact (disjoint_ball_shell_odd hRefl hSymm a.out k₁
          (leftShell_subset_annulus E' a.out (2 * k₁ + 1))).2
      · exact disjoint_of_subset_compBall hSymm hab
          (leftShell_subset_compBall E' a.out _) (ball_subset_compBall E' b.out)
    · by_cases hab : a = b
      · subst hab; exact disjoint_leftShell_rightShell hRefl hSymm hOrd a.out _ _
      · exact disjoint_of_subset_compBall hSymm hab
          (leftShell_subset_compBall E' a.out _) (rightShell_subset_compBall E' b.out _)
    · by_cases hab : a = b
      · subst hab
        have hk : k₁ ≠ k₂ := fun h ↦ hij (by subst h; rfl)
        exact disjoint_annulus_annulus hRefl hSymm a.out (by omega)
          (leftShell_subset_annulus E' a.out (2 * k₁ + 1))
          (leftShell_subset_annulus E' a.out (2 * k₂ + 1))
      · exact disjoint_of_subset_compBall hSymm hab
          (leftShell_subset_compBall E' a.out _) (leftShell_subset_compBall E' b.out _)
  have hDisj1 : IsRelDisjointFamily E' U1 := by
    intro i j hij
    rcases i with ⟨a, k₁⟩ | ⟨a, k₁⟩ <;> rcases j with ⟨b, k₂⟩ | ⟨b, k₂⟩
    · by_cases hab : a = b
      · subst hab
        have hk : k₁ ≠ k₂ := fun h ↦ hij (by subst h; rfl)
        exact disjoint_annulus_annulus hRefl hSymm a.out (by omega)
          (rightShell_subset_annulus E' a.out (2 * k₁))
          (rightShell_subset_annulus E' a.out (2 * k₂))
      · exact disjoint_of_subset_compBall hSymm hab
          (rightShell_subset_compBall E' a.out _) (rightShell_subset_compBall E' b.out _)
    · by_cases hab : a = b
      · subst hab; exact disjoint_rightShell_leftShell hRefl hSymm hOrd a.out _ _
      · exact disjoint_of_subset_compBall hSymm hab
          (rightShell_subset_compBall E' a.out _) (leftShell_subset_compBall E' b.out _)
    · by_cases hab : a = b
      · subst hab; exact disjoint_leftShell_rightShell hRefl hSymm hOrd a.out _ _
      · exact disjoint_of_subset_compBall hSymm hab
          (leftShell_subset_compBall E' a.out _) (rightShell_subset_compBall E' b.out _)
    · by_cases hab : a = b
      · subst hab
        have hk : k₁ ≠ k₂ := fun h ↦ hij (by subst h; rfl)
        exact disjoint_annulus_annulus hRefl hSymm a.out (by omega)
          (leftShell_subset_annulus E' a.out (2 * k₁))
          (leftShell_subset_annulus E' a.out (2 * k₂))
      · exact disjoint_of_subset_compBall hSymm hab
          (leftShell_subset_compBall E' a.out _) (leftShell_subset_compBall E' b.out _)
  refine ⟨E' ○ E', hE'_ctrl.comp hE'_ctrl, C, fun c ↦ ?_, fun c ↦ ?_, fun x _ ↦ ?_⟩
  · fin_cases c
    · change IsRelBounded (E' ○ E') (Set.range U0)
      rintro _ ⟨i, rfl⟩
      rcases i with q | ⟨q, k⟩ | ⟨q, k⟩
      · exact ⟨q.out, fun y hy ↦ mem_image_singleton_iff.mpr
          ⟨q.out, hRefl.refl q.out, mem_image_singleton_iff.mp hy⟩⟩
      · exact protasovRightShell_bounded hRefl hSymm hOrd q.out (2 * k + 1)
      · exact protasovLeftShell_bounded hRefl hSymm hOrd q.out (2 * k + 1)
    · change IsRelBounded (E' ○ E') (Set.range U1)
      rintro _ ⟨i, rfl⟩
      rcases i with ⟨q, k⟩ | ⟨q, k⟩
      · exact protasovRightShell_bounded hRefl hSymm hOrd q.out (2 * k)
      · exact protasovLeftShell_bounded hRefl hSymm hOrd q.out (2 * k)
  · fin_cases c
    · change IsRelDisjoint E (Set.range U0)
      exact hDisj0.range.anti_rel hEE'
    · change IsRelDisjoint E (Set.range U1)
      exact hDisj1.range.anti_rel hEE'
  · let q : Q := Quotient.mk (protasovCompSetoid E' hSymm) x
    by_cases hx1 : x ∈ E'.image {q.out}
    · exact mem_iUnion₂.mpr ⟨0, ⟨U0 (Sum.inl q), by simp [C]⟩, hx1⟩
    · have hrel : protasovCompRel E' q.out x := Quotient.exact (Quotient.out_eq q)
      let m : ℕ := Nat.find hrel
      have hm_spec : (q.out, x) ∈ relPow E' m := Nat.find_spec hrel
      have hm_ne0 : m ≠ 0 := fun hm0 ↦ by
        rw [hm0, relPow_zero, SetRel.mem_id] at hm_spec
        exact hx1 (hm_spec ▸ mem_image_singleton_iff.mpr (hRefl.refl q.out))
      have hm_ne1 : m ≠ 1 := fun hm1 ↦ by
        rw [hm1, relPow_one] at hm_spec
        exact hx1 (mem_image_singleton_iff.mpr hm_spec)
      have hm2 : 2 ≤ m := by omega
      let k₀ : ℕ := m - 2
      have hk₀_mem : x ∈ (relPow E' (k₀ + 2)).image {q.out} := by
        rw [show k₀ + 2 = m from by omega]
        exact mem_image_singleton_iff.mpr hm_spec
      have hk₀_not : x ∉ (relPow E' (k₀ + 1)).image {q.out} := fun hmem ↦
        Nat.find_min hrel (by omega : k₀ + 1 < m) (mem_image_singleton_iff.mp hmem)
      rcases Nat.even_or_odd k₀ with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hj' : k₀ = 2 * j := by omega
        rcases le_or_gt q.out x with hzx | hxz
        · exact mem_iUnion₂.mpr ⟨1, ⟨U1 (Sum.inl (q, j)), by simp [C]⟩,
            ⟨⟨hj' ▸ hk₀_mem, hj' ▸ hk₀_not⟩, hzx⟩⟩
        · exact mem_iUnion₂.mpr ⟨1, ⟨U1 (Sum.inr (q, j)), by simp [C]⟩,
            ⟨⟨hj' ▸ hk₀_mem, hj' ▸ hk₀_not⟩, hxz⟩⟩
      · rcases le_or_gt q.out x with hzx | hxz
        · exact mem_iUnion₂.mpr ⟨0, ⟨U0 (Sum.inr (Sum.inl (q, j))), by simp [C]⟩,
            ⟨⟨hj ▸ hk₀_mem, hj ▸ hk₀_not⟩, hzx⟩⟩
        · exact mem_iUnion₂.mpr ⟨0, ⟨U0 (Sum.inr (Sum.inr (q, j))), by simp [C]⟩,
            ⟨⟨hj ▸ hk₀_mem, hj ▸ hk₀_not⟩, hxz⟩⟩

/-- Every linearly ordered coarse space has asymptotic dimension at most `1`
(`HasAsymptoticDimLE 1 X`). -/
theorem hasAsymptoticDimLE_one_of_isOrderCompatible {X : Type*} [CoarseSpace X] [LinearOrder X]
    [IsOrderCompatible X] : HasAsymptoticDimLE 1 X :=
  hasProtasovAsdimLE_one_of_isOrderCompatible.hasAsymptoticDimLE

/-- Every linearly ordered coarse space satisfies `asymptoticDim X ≤ 1`. -/
theorem asymptoticDim_le_one_of_isOrderCompatible {X : Type*} [CoarseSpace X] [LinearOrder X]
    [IsOrderCompatible X] : asymptoticDim X ≤ 1 :=
  hasProtasovAsdimLE_one_of_isOrderCompatible.asymptoticDim_le

/-- The asymptotic dimension of any linearly ordered coarse space is either `0` or `1`. -/
theorem asymptoticDim_eq_zero_or_one_of_isOrderCompatible {X : Type*} [CoarseSpace X]
    [LinearOrder X] [IsOrderCompatible X] :
    asymptoticDim X = 0 ∨ asymptoticDim X = 1 := by
  have hle : asymptoticDim X ≤ (1 : ℕ) := asymptoticDim_le_one_of_isOrderCompatible
  cases hd : asymptoticDim X with
  | top =>
    rw [hd] at hle
    exact absurd hle (not_le_of_gt (WithTop.coe_lt_top 1))
  | coe n =>
    have hn : n ≤ 1 := WithTop.coe_le_coe.mp (hd ▸ hle)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

end Theorem2

/-! ### 3. Discrete Coarse Spaces and `ℕ` Lower Bounds -/

section Corollaries

/-- Every bornological coarse space `(X, CoarseSpace.ofBornology X)` has asymptotic dimension
`0`. -/
theorem asymptoticDim_ofBornology_eq_zero (X : Type*) [Bornology X] :
    @asymptoticDim X (ofBornology X) = 0 := by
  refine (@asymptoticDim_eq_zero_iff_iUnion_relPow_isControlled X (ofBornology X)).mpr
    fun V hV _ _ ↦ ?_
  obtain ⟨B, hB, hsub⟩ := (@isControlled_ofBornology_iff X _ V).mp hV
  have hpow : ∀ k : ℕ, relPow V k ⊆ SetRel.id ∪ B ×ˢ B := by
    intro k
    induction k with
    | zero => exact subset_union_left
    | succ k ih =>
      rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
      rcases ih hxy with hid₁ | ⟨hxB, hyB⟩ <;> rcases hsub hyz with hid₂ | ⟨hyB', hzB⟩
      · exact Or.inl ((SetRel.mem_id.mp hid₁).trans (SetRel.mem_id.mp hid₂))
      · rw [SetRel.mem_id.mp hid₁]
        exact Or.inr ⟨hyB', hzB⟩
      · rw [← SetRel.mem_id.mp hid₂]
        exact Or.inr ⟨hxB, hyB⟩
      · exact Or.inr ⟨hxB, hzB⟩
  exact (@isControlled_ofBornology_iff X _ _).mpr ⟨B, hB, iUnion_subset hpow⟩

/-- For every nonempty linearly ordered set `(X, ≤)`, the minimal locally convex coarse structure
`minLocallyConvexCoarse X` (`↓ℰ_≤`) has asymptotic dimension `0`. -/
theorem asymptoticDim_minLocallyConvexCoarse_eq_zero (X : Type*) [LinearOrder X] [Nonempty X] :
    @asymptoticDim X (minLocallyConvexCoarse X) = 0 := by
  rw [minLocallyConvexCoarse_def]
  exact @asymptoticDim_ofBornology_eq_zero X (@orderBornology X _ _)

/-- Every linearly ordered coarse structure on `ℕ` for which the unit-step relation
`{p : ℕ × ℕ | Int.natAbs ((p.1 : ℤ) - p.2) ≤ 1}` is controlled and whose covering bornology is
`Bornology.cofinite` has exact asymptotic dimension `1`. -/
theorem asymptoticDim_eq_one_of_step_controlled_of_isCompatibleBornology_cofinite
    {c : CoarseSpace ℕ} (hc_ord : @IsOrderCompatible ℕ c _)
    (hstep : @IsControlled ℕ c {p : ℕ × ℕ | Int.natAbs ((p.1 : ℤ) - p.2) ≤ 1})
    (hborn : @IsCompatibleBornology ℕ c Bornology.cofinite) :
    @asymptoticDim ℕ c = 1 := by
  refine (@asymptoticDim_eq_one_iff ℕ c).mpr
    ⟨@hasAsymptoticDimLE_one_of_isOrderCompatible ℕ c _ hc_ord, fun h0 ↦ ?_⟩
  let V : SetRel ℕ ℕ := {p : ℕ × ℕ | Int.natAbs ((p.1 : ℤ) - p.2) ≤ 1}
  have hRefl : V.IsRefl := ⟨fun n ↦ by simp [V]⟩
  have hSymm : V.IsSymm := ⟨fun m n hmn ↦ by
    change Int.natAbs ((n : ℤ) - m) ≤ 1
    rw [← Int.natAbs_neg, neg_sub]
    exact hmn⟩
  let W : SetRel ℕ ℕ := ⋃ k : ℕ, relPow V k
  have hPow : @IsControlled ℕ c W :=
    (@asymptoticDim_eq_zero_iff_iUnion_relPow_isControlled ℕ c).mp
      ((@asymptoticDim_eq_zero_iff ℕ c).mpr h0) V hstep hRefl hSymm
  have hchain : ∀ k : ℕ, (0, k) ∈ relPow V k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      refine ⟨k, ih, ?_⟩
      change Int.natAbs ((k : ℤ) - ((k + 1 : ℕ) : ℤ)) ≤ 1
      omega
  have hcov : (Set.univ : Set ℕ) ⊆ W.image ({(0 : ℕ)} : Set ℕ) := fun k _ ↦
    mem_image_singleton_iff.mpr (mem_iUnion.mpr ⟨k, hchain k⟩)
  have hUnivBdd : @IsBounded ℕ c (Set.univ : Set ℕ) :=
    ((@isBounded_singleton ℕ c (0 : ℕ)).image_isControlled hPow).mono hcov
  have hFin : (Set.univ : Set ℕ).Finite := by
    have hcb := (@isCompatibleBornology_iff_isBounded ℕ c Bornology.cofinite).mp hborn Set.univ
    rw [← Bornology.bot_eq_cofinite, Bornology.isBounded_bot_iff] at hcb
    exact hcb.mp hUnivBdd
  exact Set.infinite_univ hFin

/-- The standard metric coarse structure `ofPseudoMetricSpace ℕ` on `ℕ` has asymptotic dimension
`1`. -/
theorem asymptoticDim_ofPseudoMetricSpace_nat :
    @asymptoticDim ℕ (ofPseudoMetricSpace ℕ) = 1 := by
  let _ : CoarseSpace ℕ := ofPseudoMetricSpace ℕ
  have hord : IsOrderCompatible ℕ := by
    rw [isOrderCompatible_iff_left, isOrderCompatibleLeft_def]
    intro E hE
    obtain ⟨R, hR₀, hR⟩ := isControlled_ofPseudoMetricSpace_iff.mp hE
    refine ⟨{p : ℕ × ℕ | dist p.1 p.2 ≤ R},
      isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀, fun _ hp ↦ hp⟩,
      fun x y hxy hyF x' hx' ↦ ?_⟩
    rw [mem_image_singleton_iff] at hyF hx'
    have hxyR : R < (y : ℝ) - (x : ℝ) := by
      have hgt : R < dist (x : ℝ) (y : ℝ) := not_le.mp hyF
      have hlt : (x : ℝ) < (y : ℝ) := Nat.cast_lt.mpr hxy
      rwa [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hgt
    have hxx'R : (x' : ℝ) - (x : ℝ) ≤ R := by
      have hle : dist (x : ℝ) (x' : ℝ) ≤ R := hR (x, x') hx'
      rw [Real.dist_eq, abs_sub_comm] at hle
      exact (le_abs_self ((x' : ℝ) - (x : ℝ))).trans hle
    have hlt_r : (x' : ℝ) < (y : ℝ) := by linarith
    exact Nat.cast_lt.mp hlt_r
  have hstep : IsControlled {p : ℕ × ℕ | Int.natAbs ((p.1 : ℤ) - p.2) ≤ 1} :=
    isControlled_ofPseudoMetricSpace_iff.mpr ⟨1, zero_le_one, fun p hp ↦ by
      have h1 : |((p.1 : ℤ) - (p.2 : ℤ) : ℤ)| ≤ 1 := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hp
      have h2 : |((p.1 : ℤ) - (p.2 : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h1
      simpa [Nat.dist_eq] using h2⟩
  have hborn : IsCompatibleBornology ℕ Bornology.cofinite := by
    rw [isCompatibleBornology_iff_isBounded]
    intro B
    rw [isBounded_ofPseudoMetricSpace_iff, ← Bornology.bot_eq_cofinite,
      Bornology.isBounded_bot_iff]
    refine ⟨fun hB ↦ ?_, Set.Finite.isBounded⟩
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℕ)).mp hB
    obtain ⟨N, hN⟩ := exists_nat_gt R
    refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
    have hdist : dist n 0 ≤ R := Metric.mem_closedBall.mp (hR hn)
    rw [Nat.dist_eq, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg n)] at hdist
    exact Nat.cast_lt.mp (hdist.trans_lt hN)
  exact @asymptoticDim_eq_one_of_step_controlled_of_isCompatibleBornology_cofinite
    (ofPseudoMetricSpace ℕ) hord hstep hborn

/-- The universal locally finite coarse structure `univLocallyFiniteCoarse` on `ℕ` has asymptotic
dimension `1`. -/
theorem asymptoticDim_univLocallyFiniteCoarse :
    @asymptoticDim ℕ univLocallyFiniteCoarse = 1 :=
  asymptoticDim_eq_one_of_step_controlled_of_isCompatibleBornology_cofinite
    (maxLocallyConvexCoarse_nat_eq_univLocallyFiniteCoarse ▸
      isOrderCompatible_maxLocallyConvexCoarse ℕ)
    isControlled_step_univLocallyFiniteCoarse
    isCompatibleBornology_univLocallyFiniteCoarse

/-- On `ℕ` with its standard well-ordering, the maximal locally convex coarse structure
`maxLocallyConvexCoarse ℕ` (`↑ℰ_≤`) has asymptotic dimension `1`. -/
theorem asymptoticDim_maxLocallyConvexCoarse_nat :
    @asymptoticDim ℕ (maxLocallyConvexCoarse ℕ) = 1 := by
  rw [maxLocallyConvexCoarse_nat_eq_univLocallyFiniteCoarse]
  exact asymptoticDim_univLocallyFiniteCoarse

end Corollaries

end Papers.arxiv_2110_01377

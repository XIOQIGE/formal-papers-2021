module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lech Pasicki, "Nonexpansive fixed point
   theorems for primitive uniform spaces", arXiv:2104.03687 (v1),
   https://arxiv.org/abs/2104.03687. Dedicated to the public domain (2021) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/
public import Papers.arxiv_2104_03687.Defs
public import PaperLib.Topology.FixedPoint.Nadler
public import PaperLib.Topology.UniformSpace.QuasiUniformity

/-!
# Foundational Properties of Primitive Uniformities and Centers

Establishes the basic calculus of primitive uniform spaces, central points and centers of subsets
and multivalued mappings, subspace iterates, primitive nonexpansive mappings, center composition,
and the metric-space natural primitive base and asymptotic radius from Lech Pasicki,
*Nonexpansive fixed point theorems for primitive uniform spaces* (`arXiv:2104.03687v1`).
-/

public section

namespace Papers.arxiv_2104_03687

open UniformSpace Metric
open scoped ENNReal

/-! ### Primitive Uniformities -/

section UniformSpace

variable {X : Type*}

/-- The universal relation $X \times X$ belongs to any primitive uniformity. -/
lemma IsPrimitiveUniformity.univ_mem {ℬ : Set (Set (X × X))} (hℬ : IsPrimitiveUniformity ℬ) :
    Set.univ ∈ ℬ :=
  isPrimitiveUniformity_iff.mp hℬ
/-- Every primitive uniformity is a nonempty family of binary relations. -/
lemma IsPrimitiveUniformity.nonempty {ℬ : Set (Set (X × X))} (hℬ : IsPrimitiveUniformity ℬ) :
    ℬ.Nonempty :=
  ⟨Set.univ, hℬ.univ_mem⟩

/-- Every pre-uniformity on $X$ is a primitive uniformity on $X$. -/
theorem isPrimitiveUniformity_of_isPreUniformity {ℬ : Set (Set (X × X))}
    (hℬ : IsPreUniformity ℬ) : IsPrimitiveUniformity ℬ :=
  isPrimitiveUniformity_iff.mpr hℬ.univ_mem

variable (X) in
/-- For any uniform space $X$, `(uniformity X).sets` is a primitive uniformity on $X$. -/
theorem isPrimitiveUniformity_uniformity [UniformSpace X] :
    IsPrimitiveUniformity (uniformity X).sets :=
  isPrimitiveUniformity_of_isPreUniformity (isPreUniformity_uniformity X)

/-- The set ball of $X \times X$ around any nonempty set $A \subseteq X$ is $X$. -/
lemma entourageSetBall_univ_of_nonempty {A : Set X} (hA : A.Nonempty) :
    entourageSetBall (Set.univ : Set (X × X)) A = Set.univ := by
  obtain ⟨a, ha⟩ := hA
  ext y
  exact ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ mem_entourageSetBall.mpr ⟨a, ha, Set.mem_univ (a, y)⟩⟩

/-! ### Central Points and Set Centers -/

/-- Every relation covering $A$ around $x$ covers $A$ around some point of $X$. -/
lemma pointCoveringEntourages_subset_coveringEntourages (ℬ : Set (Set (X × X))) (A : Set X)
    (x : X) : pointCoveringEntourages ℬ A x ⊆ coveringEntourages ℬ A :=
  fun _ ⟨hB, hx⟩ ↦ ⟨hB, x, hx⟩

/-- `⋂₀ coveringEntourages ℬ A` is always contained in `⋂₀ pointCoveringEntourages ℬ A x`. -/
lemma sInter_coveringEntourages_subset_sInter_pointCoveringEntourages (ℬ : Set (Set (X × X)))
    (A : Set X) (x : X) :
    ⋂₀ coveringEntourages ℬ A ⊆ ⋂₀ pointCoveringEntourages ℬ A x :=
  Set.sInter_subset_sInter (pointCoveringEntourages_subset_coveringEntourages ℬ A x)

/-- Membership in `setCenter ℬ A` reduces to the reverse inclusion of covering intersections. -/
lemma mem_setCenter_iff_sInter_subset {ℬ : Set (Set (X × X))} {A : Set X} {x : X} :
    x ∈ setCenter ℬ A ↔ ⋂₀ pointCoveringEntourages ℬ A x ⊆ ⋂₀ coveringEntourages ℬ A :=
  ⟨fun h ↦ (isCentralPoint_iff.mp (mem_setCenter.mp h)).symm.subset,
    fun h ↦ mem_setCenter.mpr <| isCentralPoint_iff.mpr <|
      Set.Subset.antisymm (sInter_coveringEntourages_subset_sInter_pointCoveringEntourages ℬ A x) h⟩

/-- In a primitive uniformity $\mathcal{B}$, $X \times X$ belongs to
`pointCoveringEntourages ℬ A x`. -/
lemma univ_mem_pointCoveringEntourages {ℬ : Set (Set (X × X))} (hℬ : IsPrimitiveUniformity ℬ)
    (A : Set X) (x : X) : Set.univ ∈ pointCoveringEntourages ℬ A x :=
  ⟨hℬ.univ_mem, by rw [entouragePointBall_univ]; exact Set.subset_univ A⟩

/-- In a primitive uniformity $\mathcal{B}$ on nonempty $X$, $X \times X$ belongs to
`coveringEntourages ℬ A`. -/
lemma univ_mem_coveringEntourages [Nonempty X] {ℬ : Set (Set (X × X))}
    (hℬ : IsPrimitiveUniformity ℬ) (A : Set X) : Set.univ ∈ coveringEntourages ℬ A :=
  let ⟨x⟩ := ‹Nonempty X›
  pointCoveringEntourages_subset_coveringEntourages ℬ A x (univ_mem_pointCoveringEntourages hℬ A x)

/-- At $x \in c_{\mathcal{B}}(A)$, `pointCoveringEntourages ℬ A x = coveringEntourages ℬ A`. -/
theorem pointCoveringEntourages_eq_coveringEntourages_of_mem_setCenter {ℬ : Set (Set (X × X))}
    {A : Set X} {x : X} (hx : x ∈ setCenter ℬ A) :
    pointCoveringEntourages ℬ A x = coveringEntourages ℬ A := by
  refine Set.Subset.antisymm (pointCoveringEntourages_subset_coveringEntourages ℬ A x) ?_
  intro B hB
  refine ⟨(mem_coveringEntourages.mp hB).1, fun a ha ↦ ?_⟩
  have hmem_pt : (x, a) ∈ ⋂₀ pointCoveringEntourages ℬ A x :=
    Set.mem_sInter.mpr fun B' hB' ↦
      mem_entouragePointBall.mp ((mem_pointCoveringEntourages.mp hB').2 ha)
  have hmem_cov : (x, a) ∈ ⋂₀ coveringEntourages ℬ A :=
    mem_setCenter_iff_sInter_subset.mp hx hmem_pt
  exact mem_entouragePointBall.mpr (Set.mem_sInter.mp hmem_cov B hB)

/-- Characterization of $x \in c_{\mathcal{B}}(A)$ via `pointCoveringEntourages` equality. -/
theorem mem_setCenter_iff_pointCoveringEntourages_eq {ℬ : Set (Set (X × X))} {A : Set X} {x : X} :
    x ∈ setCenter ℬ A ↔ pointCoveringEntourages ℬ A x = coveringEntourages ℬ A :=
  ⟨pointCoveringEntourages_eq_coveringEntourages_of_mem_setCenter,
    fun h ↦ mem_setCenter.mpr (isCentralPoint_iff.mpr (by rw [h]))⟩

/-- Every central point $x \in c_{\mathcal{B}}(A)$ covers $A$ inside $B(x)$ for
$B \in \mathrm{coveringEntourages}(\mathcal{B}, A)$. -/
lemma subset_entouragePointBall_of_mem_setCenter {ℬ : Set (Set (X × X))} {A : Set X} {x : X}
    {B : Set (X × X)} (hx : x ∈ setCenter ℬ A) (hB : B ∈ coveringEntourages ℬ A) :
    A ⊆ entouragePointBall B x := by
  rw [← pointCoveringEntourages_eq_coveringEntourages_of_mem_setCenter hx] at hB
  exact (mem_pointCoveringEntourages.mp hB).2

/-! ### Multivalued Mappings and Iterated Subspace Images -/

/-- Every value of a multivalued mapping is nonempty. -/
lemma IsMultivaluedMap.nonempty {Y : Type*} {F : X → Set Y} (hF : IsMultivaluedMap F) (x : X) :
    (F x).Nonempty :=
  hF x

/-- Every singleton-valued correspondence $x \mapsto \{f(x)\}$ is a multivalued mapping. -/
@[simp]
lemma isMultivaluedMap_singleton {Y : Type*} (f : X → Y) :
    IsMultivaluedMap (fun x ↦ ({f x} : Set Y)) :=
  fun x ↦ Set.singleton_nonempty (f x)
/-- Every closed-bounded-valued mapping on a pseudometric space is a multivalued mapping. -/
lemma isMultivaluedMap_of_isClosedBoundedValued [PseudoMetricSpace X] {F : X → Set X}
    (hF : IsClosedBoundedValued F) : IsMultivaluedMap F :=
  fun x ↦ hF.nonempty x
/-- Every compact-valued mapping on a topological space is a multivalued mapping. -/
lemma isMultivaluedMap_of_isCompactValued [TopologicalSpace X] {F : X → Set X}
    (hF : IsCompactValued F) : IsMultivaluedMap F :=
  fun x ↦ hF.nonempty x

@[simp, grind =]
lemma multivaluedImage_singleton {Y : Type*} (F : X → Set Y) (x : X) :
    multivaluedImage F {x} = F x := by
  ext y; simp
@[simp, grind =]
lemma multivaluedImage_empty {Y : Type*} (F : X → Set Y) :
    multivaluedImage F ∅ = ∅ := by
  ext y; simp
/-- Monotonicity of `multivaluedImage` in the subset argument. -/
lemma multivaluedImage_mono {Y : Type*} (F : X → Set Y) {S T : Set X} (hST : S ⊆ T) :
    multivaluedImage F S ⊆ multivaluedImage F T :=
  fun _ hy ↦ let ⟨x, hx, hyx⟩ := mem_multivaluedImage.mp hy
  mem_multivaluedImage.mpr ⟨x, hST hx, hyx⟩

/-- Pointwise monotonicity of `multivaluedImage` in the mapping argument on $S$. -/
lemma multivaluedImage_mono_left {Y : Type*} {F G : X → Set Y} {S : Set X}
    (hFG : ∀ x ∈ S, F x ⊆ G x) : multivaluedImage F S ⊆ multivaluedImage G S :=
  fun _ hy ↦ let ⟨x, hx, hyx⟩ := mem_multivaluedImage.mp hy
  mem_multivaluedImage.mpr ⟨x, hx, hFG x hx hyx⟩

@[simp, grind =]
lemma multivaluedImage_union {Y : Type*} (F : X → Set Y) (S T : Set X) :
    multivaluedImage F (S ∪ T) = multivaluedImage F S ∪ multivaluedImage F T := by
  ext y; simp [or_and_right, exists_or]
@[simp]
lemma multivaluedImage_singleton_val {Y : Type*} (f : X → Y) (S : Set X) :
    multivaluedImage (fun x ↦ ({f x} : Set Y)) S = f '' S := by
  ext y; simp [eq_comm]
/-- A multivalued mapping sends nonempty subsets to nonempty subsets. -/
lemma IsMultivaluedMap.multivaluedImage_nonempty {Y : Type*} {F : X → Set Y}
    (hF : IsMultivaluedMap F) {S : Set X} (hS : S.Nonempty) :
    (multivaluedImage F S).Nonempty := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨y, hy⟩ := hF x
  exact ⟨y, mem_multivaluedImage.mpr ⟨x, hx, hy⟩⟩

/-- The sequence of iterated subspace images `iterSubspaceImage F` is antitone in $n$. -/
theorem iterSubspaceImage_antitone {Y : Type*} (F : Y → Set Y) :
    Antitone (iterSubspaceImage F) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n with
  | zero => exact Set.subset_univ _
  | succ k ih => exact multivaluedImage_mono F ih

/-- The sequence of ambient iterated subspace sets `iterSubspaceSet F` is antitone in $n$. -/
theorem iterSubspaceSet_antitone {Y : Set X} (F : Y → Set Y) :
    Antitone (iterSubspaceSet F) :=
  fun _ _ hmn ↦ Set.image_mono (iterSubspaceImage_antitone F hmn)
/-- Every ambient iterate $F^n(Y)$ is contained in $Y$. -/
lemma iterSubspaceSet_subset {Y : Set X} (F : Y → Set Y) (n : ℕ) :
    iterSubspaceSet F n ⊆ Y :=
  Subtype.coe_image_subset Y (iterSubspaceImage F n)
private lemma iterSubspaceImage_nonempty {Y : Type*} [Nonempty Y] {F : Y → Set Y}
    (hF : IsMultivaluedMap F) (n : ℕ) : (iterSubspaceImage F n).Nonempty := by
  induction n with
  | zero => exact Set.univ_nonempty
  | succ k ih => exact hF.multivaluedImage_nonempty ih

/-- Every ambient iterate $F^n(Y)$ is nonempty when $Y$ is nonempty and $F$ is multivalued. -/
theorem iterSubspaceSet_nonempty {Y : Set X} (hY : Y.Nonempty) {F : Y → Set Y}
    (hF : IsMultivaluedMap F) (n : ℕ) : (iterSubspaceSet F n).Nonempty := by
  have : Nonempty Y := hY.to_subtype
  exact (iterSubspaceImage_nonempty hF n).image Subtype.val

/-- Existence of $n \in \mathbb{N}$ with $F^n(Y) \subseteq s$ is equivalent to $n \ge 1$. -/
theorem exists_iterSubspaceSet_subset_iff_exists_pos {Y : Set X} (F : Y → Set Y) (s : Set X) :
    (∃ n : ℕ, iterSubspaceSet F n ⊆ s) ↔ ∃ n ≥ 1, iterSubspaceSet F n ⊆ s := by
  refine ⟨?_, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  rintro ⟨_ | k, hn⟩
  · exact ⟨1, le_rfl, (iterSubspaceSet_antitone F (Nat.zero_le 1)).trans hn⟩
  · exact ⟨k + 1, Nat.succ_pos k, hn⟩

/-- The singleton-valued restriction `restrictSingletonMap hf` is a multivalued mapping. -/
@[simp]
lemma isMultivaluedMap_restrictSingletonMap {Y : Set X} {f : X → X} (hf : Set.MapsTo f Y Y) :
    IsMultivaluedMap (restrictSingletonMap hf) :=
  isMultivaluedMap_singleton fun y : Y ↦ (⟨f y.1, hf y.2⟩ : Y)
/-- The $n$-th subspace iterate of `restrictSingletonMap hf` coincides with $(f^{[n]})(Y)$. -/
@[simp, grind =]
theorem iterSubspaceSet_restrictSingletonMap {Y : Set X} {f : X → X} (hf : Set.MapsTo f Y Y)
    (n : ℕ) : iterSubspaceSet (restrictSingletonMap hf) n = (f^[n]) '' Y := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : iterSubspaceSet (restrictSingletonMap hf) (k + 1) =
        f '' iterSubspaceSet (restrictSingletonMap hf) k := by
      ext x
      rw [iterSubspaceSet_def, iterSubspaceSet_def]
      simp only [iterSubspaceImage_succ, Set.mem_image, mem_multivaluedImage,
        restrictSingletonMap_apply, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨⟨f u.1, hf u.2⟩, ⟨u, hu, rfl⟩, rfl⟩
    rw [hstep, ih, ← Set.image_comp, Function.iterate_succ']

/-! ### Central Points and Centers of Mappings -/

/-- Characterization of `mapCoveringEntourages` restricting to positive indices $n \ge 1$. -/
theorem mem_mapCoveringEntourages_iff_pos {ℬ : Set (Set (X × X))} {Y : Set X} {F : Y → Set Y}
    {B : Set (X × X)} :
    B ∈ mapCoveringEntourages ℬ F ↔
      B ∈ ℬ ∧ ∃ n ≥ 1, ∃ z : X, iterSubspaceSet F n ⊆ entouragePointBall B z := by
  rw [mem_mapCoveringEntourages]
  refine and_congr_right' ⟨?_, fun ⟨n, _, z, hnz⟩ ↦ ⟨n, z, hnz⟩⟩
  rintro ⟨n, z, hnz⟩
  obtain ⟨m, hm, hmz⟩ := (exists_iterSubspaceSet_subset_iff_exists_pos F _).mp ⟨n, hnz⟩
  exact ⟨m, hm, z, hmz⟩

/-- Characterization of `pointMapCoveringEntourages` restricting to positive indices $n \ge 1$. -/
theorem mem_pointMapCoveringEntourages_iff_pos {ℬ : Set (Set (X × X))} {Y : Set X} {F : Y → Set Y}
    {x : X} {B : Set (X × X)} :
    B ∈ pointMapCoveringEntourages ℬ F x ↔
      B ∈ ℬ ∧ ∃ n ≥ 1, iterSubspaceSet F n ⊆ entouragePointBall B x := by
  rw [mem_pointMapCoveringEntourages, exists_iterSubspaceSet_subset_iff_exists_pos]
/-- Every relation covering $F^n(Y)$ around $x$ belongs to `mapCoveringEntourages ℬ F`. -/
lemma pointMapCoveringEntourages_subset_mapCoveringEntourages (ℬ : Set (Set (X × X)))
    {Y : Set X} (F : Y → Set Y) (x : X) :
    pointMapCoveringEntourages ℬ F x ⊆ mapCoveringEntourages ℬ F :=
  fun _ ⟨hB, n, hn⟩ ↦ ⟨hB, n, x, hn⟩

/-- `⋂₀ mapCoveringEntourages ℬ F` is contained in `⋂₀ pointMapCoveringEntourages ℬ F x`. -/
lemma sInter_mapCoveringEntourages_subset_sInter_pointMapCoveringEntourages
    (ℬ : Set (Set (X × X))) {Y : Set X} (F : Y → Set Y) (x : X) :
    ⋂₀ mapCoveringEntourages ℬ F ⊆ ⋂₀ pointMapCoveringEntourages ℬ F x :=
  Set.sInter_subset_sInter (pointMapCoveringEntourages_subset_mapCoveringEntourages ℬ F x)

/-- Membership in `mapCenter ℬ F` reduces to the reverse inclusion of covering intersections. -/
lemma mem_mapCenter_iff_sInter_subset {ℬ : Set (Set (X × X))} {Y : Set X} {F : Y → Set Y}
    {x : X} :
    x ∈ mapCenter ℬ F ↔
      ⋂₀ pointMapCoveringEntourages ℬ F x ⊆ ⋂₀ mapCoveringEntourages ℬ F :=
  ⟨fun h ↦ (isMapCentralPoint_iff.mp (mem_mapCenter.mp h)).symm.subset,
    fun h ↦ mem_mapCenter.mpr <| isMapCentralPoint_iff.mpr <| Set.Subset.antisymm
      (sInter_mapCoveringEntourages_subset_sInter_pointMapCoveringEntourages ℬ F x) h⟩

/-- Monotonicity of `mapCenter ℬ F` under inclusion of `pointMapCoveringEntourages`. -/
lemma mem_mapCenter_of_pointMapCoveringEntourages_subset {ℬ : Set (Set (X × X))} {Y : Set X}
    {F : Y → Set Y} {x y : X} (hx : x ∈ mapCenter ℬ F)
    (hxy : pointMapCoveringEntourages ℬ F x ⊆ pointMapCoveringEntourages ℬ F y) :
    y ∈ mapCenter ℬ F :=
  mem_mapCenter_iff_sInter_subset.mpr <|
    (Set.sInter_subset_sInter hxy).trans (mem_mapCenter_iff_sInter_subset.mp hx)

/-- In a primitive uniformity $\mathcal{B}$, $X \times X$ belongs to
`pointMapCoveringEntourages ℬ F x`. -/
lemma univ_mem_pointMapCoveringEntourages {ℬ : Set (Set (X × X))} (hℬ : IsPrimitiveUniformity ℬ)
    {Y : Set X} (F : Y → Set Y) (x : X) :
    Set.univ ∈ pointMapCoveringEntourages ℬ F x :=
  ⟨hℬ.univ_mem, 0, by rw [entouragePointBall_univ]; exact Set.subset_univ _⟩

/-- In a primitive uniformity $\mathcal{B}$ on nonempty $X$, $X \times X$ belongs to
`mapCoveringEntourages ℬ F`. -/
lemma univ_mem_mapCoveringEntourages [Nonempty X] {ℬ : Set (Set (X × X))}
    (hℬ : IsPrimitiveUniformity ℬ) {Y : Set X} (F : Y → Set Y) :
    Set.univ ∈ mapCoveringEntourages ℬ F :=
  let ⟨x⟩ := ‹Nonempty X›
  pointMapCoveringEntourages_subset_mapCoveringEntourages ℬ F x
    (univ_mem_pointMapCoveringEntourages hℬ F x)

/-! ### Primitive Nonexpansiveness and Center Composition -/

/-- Pointwise reformulation of `IsPrimitiveNonexpansive` on point balls. -/
theorem isPrimitiveNonexpansive_iff_forall_subset {ℬ : Set (Set (X × X))} {F : X → Set X} :
    IsPrimitiveNonexpansive ℬ F ↔
      ∀ x : X, ∀ B ∈ ℬ, ∀ y ∈ entouragePointBall B x, F y ⊆ entourageSetBall B (F x) := by
  rw [isPrimitiveNonexpansive_iff]
  refine forall_congr' fun x ↦ forall₂_congr fun B _ ↦ ?_
  exact ⟨fun h y hy _ hz ↦ h (mem_multivaluedImage.mpr ⟨y, hy, hz⟩),
    fun h _ hz ↦ let ⟨y, hy, hzy⟩ := mem_multivaluedImage.mp hz; h y hy hzy⟩

/-- Pointwise reformulation of `IsPrimitiveNonexpansiveMap` on point balls. -/
theorem isPrimitiveNonexpansiveMap_iff_forall_mem {ℬ : Set (Set (X × X))} {f : X → X} :
    IsPrimitiveNonexpansiveMap ℬ f ↔
      ∀ x : X, ∀ B ∈ ℬ, ∀ y ∈ entouragePointBall B x, f y ∈ entouragePointBall B (f x) := by
  rw [isPrimitiveNonexpansiveMap_iff]
  refine forall_congr' fun _ ↦ forall₂_congr fun _ _ ↦ Set.image_subset_iff

/-- A singleton correspondence $x \mapsto \{f(x)\}$ is primitive nonexpansive iff $f$ is. -/
@[simp]
theorem isPrimitiveNonexpansive_singleton_iff {ℬ : Set (Set (X × X))} {f : X → X} :
    IsPrimitiveNonexpansive ℬ (fun x ↦ {f x}) ↔ IsPrimitiveNonexpansiveMap ℬ f := by
  simp only [isPrimitiveNonexpansive_iff, isPrimitiveNonexpansiveMap_iff,
    multivaluedImage_singleton_val, entourageSetBall_singleton]

/-- When $c_{\mathcal{B}}(F(x)) = \{u\}$, `centerComp ℬ F x` evaluates to $u$. -/
theorem centerComp_eq_of_setCenter_eq_singleton {ℬ : Set (Set (X × X))} {F : X → Set X} {x u : X}
    (h : setCenter ℬ (F x) = {u}) : centerComp ℬ F x = u := by
  classical
  have hex : ∃ v : X, setCenter ℬ (F x) = {v} := ⟨u, h⟩
  rw [centerComp_def]
  simp only [hex, ↓reduceDIte]
  exact Set.singleton_eq_singleton_iff.mp (hex.choose_spec.symm.trans h)

/-- Whenever $c_{\mathcal{B}}(F(x))$ is a singleton, it equals `{centerComp ℬ F x}`. -/
theorem setCenter_eq_singleton_centerComp {ℬ : Set (Set (X × X))} {F : X → Set X} {x : X}
    (h : ∃ u : X, setCenter ℬ (F x) = {u}) :
    setCenter ℬ (F x) = {centerComp ℬ F x} := by
  obtain ⟨u, hu⟩ := h
  rw [centerComp_eq_of_setCenter_eq_singleton hu, hu]

/-- Whenever $c_{\mathcal{B}}(F(x))$ is a singleton, `centerComp ℬ F x ∈ setCenter ℬ (F x)`. -/
theorem centerComp_mem_setCenter {ℬ : Set (Set (X × X))} {F : X → Set X} {x : X}
    (h : ∃ u : X, setCenter ℬ (F x) = {u}) :
    centerComp ℬ F x ∈ setCenter ℬ (F x) := by
  rw [setCenter_eq_singleton_centerComp h]
  exact Set.mem_singleton _
/-- Whenever $c_{\mathcal{B}}(F(x))$ is a singleton contained in $F(x)$,
`centerComp ℬ F x ∈ F x`. -/
theorem centerComp_mem_apply {ℬ : Set (Set (X × X))} {F : X → Set X} {x : X}
    (h : ∃ u : X, setCenter ℬ (F x) = {u}) (hsub : setCenter ℬ (F x) ⊆ F x) :
    centerComp ℬ F x ∈ F x :=
  hsub (centerComp_mem_setCenter h)

/-- Invariance of $Y$ under `centerComp ℬ F` when singleton centers lie in $F(y)$ and
$F(Y) \subseteq Y$. -/
theorem mapsTo_centerComp_of_multivaluedImage_subset {ℬ : Set (Set (X × X))} {F : X → Set X}
    {Y : Set X} (hsingle : ∀ y ∈ Y, ∃ u : X, setCenter ℬ (F y) = {u})
    (hsub : ∀ y ∈ Y, setCenter ℬ (F y) ⊆ F y) (hFY : multivaluedImage F Y ⊆ Y) :
    Set.MapsTo (centerComp ℬ F) Y Y :=
  fun y hy ↦ hFY (mem_multivaluedImage.mpr
    ⟨y, hy, centerComp_mem_apply (hsingle y hy) (hsub y hy)⟩)

/-- A fixed point of `centerComp ℬ F` with $c_{\mathcal{B}}(F(x)) = \{u\} \subseteq F(x)$ is a
fixed point of $F$. -/
theorem isMultivaluedFixedPt_of_isFixedPt_centerComp {ℬ : Set (Set (X × X))} {F : X → Set X}
    {x : X} (h : ∃ u : X, setCenter ℬ (F x) = {u}) (hsub : setCenter ℬ (F x) ⊆ F x)
    (hfix : Function.IsFixedPt (centerComp ℬ F) x) :
    Function.IsMultivaluedFixedPt F x := by
  have hmem : centerComp ℬ F x ∈ F x := centerComp_mem_apply h hsub
  rwa [hfix.eq, ← Function.isMultivaluedFixedPt_iff] at hmem

end UniformSpace

/-! ### Metric Natural Primitive Base and Asymptotic Radius -/

section MetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- Every open metric relation of positive radius $r > 0$ belongs to `naturalPrimitiveBase X`. -/
lemma dist_lt_mem_naturalPrimitiveBase {r : ℝ} (hr : 0 < r) :
    {p : X × X | dist p.1 p.2 < r} ∈ naturalPrimitiveBase X :=
  mem_naturalPrimitiveBase_iff.mpr (Or.inl ⟨r, hr, rfl⟩)
variable (X) in
/-- The universal relation $X \times X$ belongs to `naturalPrimitiveBase X`. -/
lemma univ_mem_naturalPrimitiveBase : Set.univ ∈ naturalPrimitiveBase X :=
  mem_naturalPrimitiveBase_iff.mpr (Or.inr rfl)
variable (X) in
/-- The natural primitive base of any pseudometric space is a primitive uniformity. -/
theorem isPrimitiveUniformity_naturalPrimitiveBase :
    IsPrimitiveUniformity (naturalPrimitiveBase X) :=
  isPrimitiveUniformity_iff.mpr (univ_mem_naturalPrimitiveBase X)
/-- Every member of `naturalPrimitiveBase X` is a reflexive entourage on $X$. -/
lemma isEntourage_of_mem_naturalPrimitiveBase {B : Set (X × X)} (hB : B ∈ naturalPrimitiveBase X) :
    IsEntourage B := by
  rcases mem_naturalPrimitiveBase_iff.mp hB with ⟨r, hr, rfl⟩ | rfl
  · exact isEntourage_of_forall_refl fun x ↦ by simp [hr]
  · exact isEntourage_univ

/-- Every member of `naturalPrimitiveBase X` is a symmetric relation on $X$. -/
lemma entourageSymm_eq_of_mem_naturalPrimitiveBase {B : Set (X × X)}
    (hB : B ∈ naturalPrimitiveBase X) : entourageSymm B = B := by
  rcases mem_naturalPrimitiveBase_iff.mp hB with ⟨r, _, rfl⟩ | rfl
  · ext ⟨x, y⟩; simp [dist_comm]
  · exact entourageSymm_univ

/-- The point ball of $\{(u, v) \mid d(u, v) < r\}$ at $x$ equals `Metric.ball x r`. -/
@[simp]
theorem entouragePointBall_dist_lt (x : X) (r : ℝ) :
    entouragePointBall {p : X × X | dist p.1 p.2 < r} x = ball x r := by
  ext y; simp [mem_ball, dist_comm]
/-- The set ball of $\{(u, v) \mid d(u, v) < r\}$ around $A$ equals $\bigcup_{a \in A} B(a, r)$. -/
@[simp]
theorem entourageSetBall_dist_lt (A : Set X) (r : ℝ) :
    entourageSetBall {p : X × X | dist p.1 p.2 < r} A = ⋃ a ∈ A, ball a r := by
  rw [entourageSetBall_def]
  simp only [entouragePointBall_dist_lt]

/-- Bridge equating the point ball of $\{(u, v) \mid d(u, v) < r\}$ with `Metric.eball`. -/
theorem entouragePointBall_dist_lt_eq_eball (x : X) (r : ℝ) :
    entouragePointBall {p : X × X | dist p.1 p.2 < r} x = eball x (ENNReal.ofReal r) := by
  rw [entouragePointBall_dist_lt, eball_ofReal]

/-- Bridge equating the point ball of $X \times X$ at $x$ with `Metric.eball x ⊤`. -/
theorem entouragePointBall_univ_eq_eball_top (x : X) :
    entouragePointBall (Set.univ : Set (X × X)) x = eball x ⊤ := by
  rw [entouragePointBall_univ, eball_top]
variable {Y : Set X}

/-- Restricting `iterRadiusAt` to positive iterate indices $n \ge 1$ yields the identical value. -/
theorem iterRadiusAt_eq_iInf_pos (F : Y → Set Y) (x : X) :
    iterRadiusAt F x =
      ⨅ (t : ℝ≥0∞) (_ : 0 < t) (_ : ∃ n ≥ 1, iterSubspaceSet F n ⊆ eball x t), t := by
  rw [iterRadiusAt_def]
  simp only [exists_iterSubspaceSet_subset_iff_exists_pos]

/-- Single-infimum characterization of the asymptotic radius $r(F)$. -/
theorem iterRadius_eq_iInf (F : Y → Set Y) :
    iterRadius F =
      ⨅ (t : ℝ≥0∞) (_ : 0 < t) (_ : ∃ (z : X) (n : ℕ), iterSubspaceSet F n ⊆ eball z t), t := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun ⟨z, n, hzn⟩ ↦ ?_
    exact (iInf_le (iterRadiusAt F) z).trans (iInf₂_le_of_le t ht (iInf_le _ ⟨n, hzn⟩))
  · refine le_iInf fun z ↦ le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun ⟨n, hzn⟩ ↦ ?_
    exact iInf₂_le_of_le t ht (iInf_le _ ⟨z, n, hzn⟩)

/-- The global asymptotic radius `iterRadius F` bounds `iterRadiusAt F x` from below. -/
lemma iterRadius_le_iterRadiusAt (F : Y → Set Y) (x : X) :
    iterRadius F ≤ iterRadiusAt F x :=
  iInf_le (iterRadiusAt F) x

/-- A point $x \in X$ belongs to `metricMapCenter F` iff `iterRadiusAt F x ≤ iterRadius F`. -/
theorem mem_metricMapCenter_iff_le {F : Y → Set Y} {x : X} :
    x ∈ metricMapCenter F ↔ iterRadiusAt F x ≤ iterRadius F :=
  ⟨fun h ↦ (mem_metricMapCenter.mp h).le,
    fun h ↦ mem_metricMapCenter.mpr (le_antisymm h (iterRadius_le_iterRadiusAt F x))⟩

@[grind =]
lemma iterSubspaceSet_subset_eball_ofReal_iff (F : Y → Set Y) (n : ℕ) (x : X) (r : ℝ) :
    iterSubspaceSet F n ⊆ eball x (ENNReal.ofReal r) ↔ iterSubspaceSet F n ⊆ ball x r := by
  rw [eball_ofReal]
lemma iterSubspaceSet_subset_eball_top (F : Y → Set Y) (n : ℕ) (x : X) :
    iterSubspaceSet F n ⊆ eball x ⊤ := by
  rw [eball_top]
  exact Set.subset_univ _
/-- Any positive radius $t > 0$ covering $F^n(Y)$ around $x$ upper-bounds `iterRadiusAt F x`. -/
lemma iterRadiusAt_le_of_iterSubspaceSet_subset_eball {F : Y → Set Y} {x : X} {t : ℝ≥0∞} {n : ℕ}
    (ht : 0 < t) (hsub : iterSubspaceSet F n ⊆ eball x t) :
    iterRadiusAt F x ≤ t :=
  iInf₂_le_of_le t ht (iInf_le _ ⟨n, hsub⟩)
/-- Any $r > 0$ with $F^n(Y) \subseteq B(x, r)$ yields `iterRadiusAt F x ≤ ENNReal.ofReal r`. -/
theorem iterRadiusAt_le_ofReal_of_iterSubspaceSet_subset_ball {F : Y → Set Y} {x : X} {r : ℝ}
    {n : ℕ} (hr : 0 < r) (hsub : iterSubspaceSet F n ⊆ ball x r) :
    iterRadiusAt F x ≤ ENNReal.ofReal r :=
  iterRadiusAt_le_of_iterSubspaceSet_subset_eball (ENNReal.ofReal_pos.mpr hr)
    ((iterSubspaceSet_subset_eball_ofReal_iff F n x r).mpr hsub)

/-- Whenever `iterRadiusAt F x < t`, some iterate $F^n(Y)$ is contained in `Metric.eball x t`. -/
theorem exists_iterSubspaceSet_subset_eball_of_iterRadiusAt_lt {F : Y → Set Y} {x : X} {t : ℝ≥0∞}
    (hlt : iterRadiusAt F x < t) :
    ∃ n : ℕ, iterSubspaceSet F n ⊆ eball x t := by
  rw [iterRadiusAt_def] at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨s, _, ⟨n, hn⟩, hst⟩ := hlt
  exact ⟨n, hn.trans (eball_subset_eball hst.le)⟩

/-- Whenever `iterRadiusAt F x < ENNReal.ofReal r`, some $F^n(Y)$ lies in `Metric.ball x r`. -/
theorem exists_iterSubspaceSet_subset_ball_of_iterRadiusAt_lt {F : Y → Set Y} {x : X} {r : ℝ}
    (hlt : iterRadiusAt F x < ENNReal.ofReal r) :
    ∃ n : ℕ, iterSubspaceSet F n ⊆ ball x r := by
  obtain ⟨n, hn⟩ := exists_iterSubspaceSet_subset_eball_of_iterRadiusAt_lt hlt
  exact ⟨n, (iterSubspaceSet_subset_eball_ofReal_iff F n x r).mp hn⟩

/-- Any $r > 0$ covering $F^n(Y)$ around $z \in X$ upper-bounds `iterRadius F`. -/
theorem iterRadius_le_ofReal_of_iterSubspaceSet_subset_ball {F : Y → Set Y} {z : X} {r : ℝ}
    {n : ℕ} (hr : 0 < r) (hsub : iterSubspaceSet F n ⊆ ball z r) :
    iterRadius F ≤ ENNReal.ofReal r :=
  (iterRadius_le_iterRadiusAt F z).trans
    (iterRadiusAt_le_ofReal_of_iterSubspaceSet_subset_ball hr hsub)

/-- Whenever `iterRadius F < ENNReal.ofReal r`, some $F^n(Y) \subseteq B(z, r)$ for $z \in X$. -/
theorem exists_iterSubspaceSet_subset_ball_of_iterRadius_lt {F : Y → Set Y} {r : ℝ}
    (hlt : iterRadius F < ENNReal.ofReal r) :
    ∃ (z : X) (n : ℕ), iterSubspaceSet F n ⊆ ball z r := by
  rw [iterRadius_def] at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨z, hz⟩ := hlt
  obtain ⟨n, hn⟩ := exists_iterSubspaceSet_subset_ball_of_iterRadiusAt_lt hz
  exact ⟨z, n, hn⟩

end MetricSpace

end Papers.arxiv_2104_03687

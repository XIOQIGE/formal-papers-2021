module

public import Papers.arxiv_2102_02053.Orderings
public import PaperLib.Topology.Coarse.AsymptoticDimension

/-!
# Cellular and Ordinal Coarse Spaces

This module formalizes the foundational definitions and properties of cellular and ordinal coarse
spaces from the opening of Section 3 of Igor Protasov, *Selectors and orderings of coarse spaces*
(`main.tex`, arXiv:2102.02053): cellular entourages and cellular
coarse spaces, equivalence with $\mathrm{asdim}(X, \mathcal{E}) = 0$ on connected spaces,
cellularity of discrete and ultrametric coarse spaces, ordinal coarse spaces and their
linearly-ordered-base characterization, coexistence of a single well-ordered cellular base, and
a formal counterexample and repair for the linearly-ordered-base claim on line 450.

## Main declarations

- `Papers.arxiv_2102_02053.IsCellularEntourage`, `Papers.arxiv_2102_02053.IsCellularCoarse`,
  `Papers.arxiv_2102_02053.IsOrdinalCoarse`.
- `Papers.arxiv_2102_02053.generateFrom_eq_of_isCellular_directed`,
  `Papers.arxiv_2102_02053.isBase_of_generateFrom_isCellular_directed`.
- `Papers.arxiv_2102_02053.isCellularCoarse_iff_isConnected_and_asymptoticDim_eq_zero`,
  `Papers.arxiv_2102_02053.isCellularCoarse_iff_asymptoticDim_eq_zero`.
- `Papers.arxiv_2102_02053.IsDiscreteCoarse.isCellularCoarse`,
  `Papers.arxiv_2102_02053.isCellularCoarse_ofPseudoMetricSpace_of_isUltrametricDist`.
- `Papers.arxiv_2102_02053.exists_cofinal_wellFounded_subset`,
  `Papers.arxiv_2102_02053.isOrdinalCoarse_iff_exists_linear_isBase`,
  `Papers.arxiv_2102_02053.isCellularCoarse_and_isOrdinalCoarse_of_exists_linear_cellular_isBase`,
  `Papers.arxiv_2102_02053.exists_wellOrdered_cellular_isBase`.
- `Papers.arxiv_2102_02053.isOrdinalCoarse_ofPseudoMetricSpace_real`,
  `Papers.arxiv_2102_02053.not_isCellularCoarse_ofPseudoMetricSpace_real`.
- `Papers.arxiv_2102_02053.isCellularCoarse_ofBornology_bot_nat`,
  `Papers.arxiv_2102_02053.isOrdinalCoarse_ofBornology_bot_nat`.

## Source correspondence

- Specification file: `main.tex` (Section 3, lines 436–453):
  - Cellular entourages and cellular coarse spaces, $\mathrm{asdim}(X, \mathcal{E}) = 0$:
    `Papers.arxiv_2102_02053.IsCellularEntourage`, `Papers.arxiv_2102_02053.IsCellularCoarse`,
    `Papers.arxiv_2102_02053.isCellularCoarse_iff_asymptoticDim_eq_zero`.
  - Cellularity of discrete and ultrametric coarse spaces:
    `Papers.arxiv_2102_02053.IsDiscreteCoarse.isCellularCoarse`,
    `Papers.arxiv_2102_02053.isCellularCoarse_ofPseudoMetricSpace_of_isUltrametricDist`.
  - Ordinal coarse spaces: `Papers.arxiv_2102_02053.IsOrdinalCoarse`,
    `Papers.arxiv_2102_02053.isOrdinalCoarse_iff_exists_linear_isBase`.

## Formalization notes

Line 450 of `main.tex` asserts that any coarse space with a base
linearly ordered by inclusion is cellular. The Euclidean line `(ℝ, ofPseudoMetricSpace ℝ)` has
the well-ordered base `{ {(x, y) | dist x y ≤ n} | n : ℕ }`
(`isOrdinalCoarse_ofPseudoMetricSpace_real`), yet `¬ IsCellularCoarse ℝ` since `asdim ℝ = 1`
(`not_isCellularCoarse_ofPseudoMetricSpace_real`). Linearly ordered bases instead characterize
ordinal coarse spaces (`isOrdinalCoarse_iff_exists_linear_isBase`), and a linearly ordered base of
*cellular* entourages yields cellular ordinality
(`isCellularCoarse_and_isOrdinalCoarse_of_exists_linear_cellular_isBase`).
-/

@[expose] public section

namespace Papers.arxiv_2102_02053

open Set Function Order
open scoped SetRel
open CoarseSpace

section CellularAndOrdinal

variable {X : Type*}

/-- An entourage `E : SetRel X X` in a coarse space `X` is **cellular** if it is controlled and
is an equivalence relation (`IsRefl`, `IsSymm`, `IsTrans`). -/
def IsCellularEntourage [CoarseSpace X] (E : SetRel X X) : Prop :=
  IsControlled E ∧ E.IsRefl ∧ E.IsSymm ∧ E.IsTrans

theorem isCellularEntourage_def [CoarseSpace X] (E : SetRel X X) :
    IsCellularEntourage E ↔ IsControlled E ∧ E.IsRefl ∧ E.IsSymm ∧ E.IsTrans := Iff.rfl

@[simp, grind =] theorem isCellularEntourage_iff [CoarseSpace X] {E : SetRel X X} :
    IsCellularEntourage E ↔ IsControlled E ∧ E.IsRefl ∧ E.IsSymm ∧ E.IsTrans := Iff.rfl

/-- Every cellular entourage is controlled. -/
theorem IsCellularEntourage.isControlled [CoarseSpace X] {E : SetRel X X}
    (hE : IsCellularEntourage E) : IsControlled E := hE.1

/-- Every cellular entourage is reflexive. -/
theorem IsCellularEntourage.isRefl [CoarseSpace X] {E : SetRel X X}
    (hE : IsCellularEntourage E) : E.IsRefl := hE.2.1

/-- Every cellular entourage is symmetric. -/
theorem IsCellularEntourage.isSymm [CoarseSpace X] {E : SetRel X X}
    (hE : IsCellularEntourage E) : E.IsSymm := hE.2.2.1

/-- Every cellular entourage is transitive. -/
theorem IsCellularEntourage.isTrans [CoarseSpace X] {E : SetRel X X}
    (hE : IsCellularEntourage E) : E.IsTrans := hE.2.2.2

/-- Characterization of `IsCellularEntourage` via `Equivalence`. -/
theorem isCellularEntourage_iff_equivalence [CoarseSpace X] {E : SetRel X X} :
    IsCellularEntourage E ↔ IsControlled E ∧ Equivalence (fun x y : X ↦ (x, y) ∈ E) :=
  ⟨fun h ↦ ⟨h.1, ⟨h.2.1.refl, fun {x y} hxy ↦ @SetRel.symm X E x y h.2.2.1 hxy,
      fun {x y z} h₁ h₂ ↦ @SetRel.trans X E x y z h.2.2.2 h₁ h₂⟩⟩,
    fun ⟨hc, heq⟩ ↦ ⟨hc, ⟨heq.refl⟩, ⟨fun _ _ h ↦ heq.symm h⟩, ⟨fun _ _ _ h₁ h₂ ↦ heq.trans h₁ h₂⟩⟩⟩

variable (X) in
/-- A coarse space `X` is **cellular** if it is coarsely connected and admits a coarse base
consisting of cellular entourages. -/
def IsCellularCoarse [CoarseSpace X] : Prop :=
  IsConnected X ∧ ∃ ℬ : Set (SetRel X X), IsBase ℬ ∧ ∀ E ∈ ℬ, IsCellularEntourage E

theorem isCellularCoarse_def [CoarseSpace X] :
    IsCellularCoarse X ↔
      IsConnected X ∧ ∃ ℬ : Set (SetRel X X), IsBase ℬ ∧ ∀ E ∈ ℬ, IsCellularEntourage E :=
  Iff.rfl

@[simp, grind =] theorem isCellularCoarse_iff [CoarseSpace X] :
    IsCellularCoarse X ↔
      IsConnected X ∧ ∃ ℬ : Set (SetRel X X), IsBase ℬ ∧ ∀ E ∈ ℬ, IsCellularEntourage E :=
  Iff.rfl

/-- Every cellular coarse space is coarsely connected. -/
theorem IsCellularCoarse.isConnected [CoarseSpace X] (h : IsCellularCoarse X) : IsConnected X := h.1

/-- Every cellular coarse space admits a base of cellular entourages. -/
theorem IsCellularCoarse.exists_isBase [CoarseSpace X] (h : IsCellularCoarse X) :
    ∃ ℬ : Set (SetRel X X), IsBase ℬ ∧ ∀ E ∈ ℬ, IsCellularEntourage E := h.2

/-- In the coarse structure generated by a nonempty directed family `G` of equivalence relations,
a relation `E` is controlled iff it is contained in some member of `G`. -/
theorem generateFrom_eq_of_isCellular_directed {G : Set (SetRel X X)} (hne : G.Nonempty)
    (hdir : DirectedOn (· ⊆ ·) G)
    (heq : ∀ F ∈ G, F.IsRefl ∧ F.IsSymm ∧ F.IsTrans) {E : SetRel X X} :
    @IsControlled X (generateFrom G) E ↔ ∃ F ∈ G, E ⊆ F := by
  let P : Set (SetRel X X) := {E | ∃ F ∈ G, E ⊆ F}
  have hid : SetRel.id ∈ P :=
    let ⟨F, hFG⟩ := hne
    ⟨F, hFG, @SetRel.id_subset X F (heq F hFG).1⟩
  have hsub : ∀ ⦃A B : SetRel X X⦄, A ∈ P → B ⊆ A → B ∈ P :=
    fun _ _ ⟨F, hFG, hAF⟩ hBA ↦ ⟨F, hFG, hBA.trans hAF⟩
  have hunion : ∀ ⦃A B : SetRel X X⦄, A ∈ P → B ∈ P → A ∪ B ∈ P :=
    fun _ _ ⟨F₁, hF₁, hAF₁⟩ ⟨F₂, hF₂, hBF₂⟩ ↦ by
      rcases hdir F₁ hF₁ F₂ hF₂ with ⟨F, hFG, h₁, h₂⟩
      exact ⟨F, hFG, union_subset (hAF₁.trans h₁) (hBF₂.trans h₂)⟩
  have hinv : ∀ ⦃A : SetRel X X⦄, A ∈ P → A.inv ∈ P := fun _ ⟨F, hFG, hAF⟩ ↦ by
    refine ⟨F, hFG, ?_⟩
    have hsymm : F.IsSymm := (heq F hFG).2.1
    rw [← @SetRel.inv_eq_self X F hsymm]
    exact SetRel.inv_mono hAF
  have hcomp : ∀ ⦃A B : SetRel X X⦄, A ∈ P → B ∈ P → A ○ B ∈ P :=
    fun _ _ ⟨F₁, hF₁, hAF₁⟩ ⟨F₂, hF₂, hBF₂⟩ ↦ by
      rcases hdir F₁ hF₁ F₂ hF₂ with ⟨F, hFG, h₁, h₂⟩
      have htr : F.IsTrans := (heq F hFG).2.2
      exact ⟨F, hFG, (SetRel.comp_subset_comp (hAF₁.trans h₁) (hBF₂.trans h₂)).trans
        (@SetRel.comp_subset_self X F htr)⟩
  let cP : CoarseSpace X := ofIsControlled P hid hsub hunion hinv hcomp
  refine ⟨fun hE ↦ (generateFrom_le_iff.mpr fun F hFG ↦ ⟨F, hFG, Subset.rfl⟩ : _ ≤ cP) hE, ?_⟩
  rintro ⟨F, hFG, hEF⟩
  exact @IsControlled.mono X (generateFrom G) F E (isControlled_generateFrom_of_mem hFG) hEF

/-- A nonempty directed family `G` of equivalence relations is a coarse base for
`generateFrom G`. -/
theorem isBase_of_generateFrom_isCellular_directed {G : Set (SetRel X X)} (hne : G.Nonempty)
    (hdir : DirectedOn (· ⊆ ·) G)
    (heq : ∀ F ∈ G, F.IsRefl ∧ F.IsSymm ∧ F.IsTrans) :
    @IsBase X (generateFrom G) G :=
  (@isBase_iff_isControlled_iff X (generateFrom G) G).mpr fun _ ↦
    generateFrom_eq_of_isCellular_directed hne hdir heq

private def relHull (E : SetRel X X) : SetRel X X :=
  ⋃ k : ℕ, relPow (SetRel.id ∪ E ∪ E.inv) k

private lemma subset_relHull (E : SetRel X X) : E ⊆ relHull E := by
  refine subset_trans ?_ (subset_iUnion (fun k ↦ relPow (SetRel.id ∪ E ∪ E.inv) k) 1)
  rw [relPow_one]
  exact subset_union_right.trans subset_union_left

private lemma relHull_mono {E₁ E₂ : SetRel X X} (h : E₁ ⊆ E₂) :
    relHull E₁ ⊆ relHull E₂ :=
  iUnion_mono fun k ↦ relPow_mono
    (union_subset_union (union_subset_union_right SetRel.id h) (SetRel.inv_mono h)) k

private lemma relHull_equivalence (E : SetRel X X) :
    (relHull E).IsRefl ∧ (relHull E).IsSymm ∧ (relHull E).IsTrans := by
  let V : SetRel X X := SetRel.id ∪ E ∪ E.inv
  have hSymm : V.IsSymm := isSymm_id_union_inv E
  refine ⟨⟨fun x ↦ mem_iUnion.mpr ⟨0, rfl⟩⟩, ⟨fun x y hxy ↦ ?_⟩, ⟨fun x y z hxy hyz ↦ ?_⟩⟩
  · rcases mem_iUnion.mp hxy with ⟨k, hk⟩
    have hinv : (y, x) ∈ (relPow V k).inv := hk
    rw [@relPow_inv_of_isSymm X V hSymm k] at hinv
    exact mem_iUnion.mpr ⟨k, hinv⟩
  · rcases mem_iUnion.mp hxy with ⟨k₁, hk₁⟩
    rcases mem_iUnion.mp hyz with ⟨k₂, hk₂⟩
    exact mem_iUnion.mpr ⟨k₁ + k₂, (relPow_add V k₁ k₂).symm ▸ ⟨y, hk₁, hk₂⟩⟩

/-- A coarse space is cellular iff it is coarsely connected and has asymptotic dimension `0`. -/
theorem isCellularCoarse_iff_isConnected_and_asymptoticDim_eq_zero [CoarseSpace X] :
    IsCellularCoarse X ↔ IsConnected X ∧ asymptoticDim X = 0 := by
  refine ⟨fun ⟨hconn, ℬ, hℬ, hcell⟩ ↦ ⟨hconn, ?_⟩, fun ⟨hconn, hasdim⟩ ↦ ⟨hconn, ?_⟩⟩
  · refine asymptoticDim_eq_zero_iff_iUnion_relPow_isControlled.mpr fun V hV _ _ ↦ ?_
    rcases hℬ.exists_subset hV with ⟨F, hFℬ, hVF⟩
    have hFcell := hcell F hFℬ
    have hpow : ∀ k : ℕ, relPow V k ⊆ F := fun k ↦ by
      induction k with
      | zero => exact @SetRel.id_subset X F hFcell.isRefl
      | succ _ ih =>
        exact (SetRel.comp_subset_comp ih hVF).trans (@SetRel.comp_subset_self X F hFcell.isTrans)
    exact hFcell.isControlled.mono (iUnion_subset hpow)
  · rw [asymptoticDim_eq_zero_iff_iUnion_relPow_isControlled] at hasdim
    refine ⟨relHull '' {E : SetRel X X | IsControlled E}, ⟨?_, fun E hE ↦ ?_⟩, ?_⟩
    · rintro _ ⟨E, hE, rfl⟩
      exact hasdim _ hE.symm_refl_superset (isRefl_id_union_inv E) (isSymm_id_union_inv E)
    · exact ⟨relHull E, ⟨E, hE, rfl⟩, subset_relHull E⟩
    · rintro _ ⟨E, hE, rfl⟩
      exact ⟨hasdim _ hE.symm_refl_superset (isRefl_id_union_inv E) (isSymm_id_union_inv E),
        relHull_equivalence E⟩

/-- A connected coarse space is cellular iff its asymptotic dimension is `0`. -/
theorem isCellularCoarse_iff_asymptoticDim_eq_zero [CoarseSpace X] [IsConnected X] :
    IsCellularCoarse X ↔ asymptoticDim X = 0 :=
  isCellularCoarse_iff_isConnected_and_asymptoticDim_eq_zero.trans
    ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

/-- Every discrete coarse space is cellular. -/
theorem IsDiscreteCoarse.isCellularCoarse [CoarseSpace X] (h : IsDiscreteCoarse X) :
    IsCellularCoarse X := by
  refine isCellularCoarse_iff_isConnected_and_asymptoticDim_eq_zero.mpr ⟨h.isConnected, ?_⟩
  rw [isDiscreteCoarse_iff_eq_ofBornology_toBornology.mp h]
  refine (@asymptoticDim_eq_zero_iff_iUnion_relPow_isControlled X
    (@ofBornology X (toBornology X))).mpr fun V hV _ _ ↦ ?_
  rcases (@isControlled_ofBornology_iff X (toBornology X) V).mp hV with ⟨B, hB, hVB⟩
  have hpow : ∀ k : ℕ, relPow V k ⊆ SetRel.id ∪ B ×ˢ B := fun k ↦ by
    induction k with
    | zero => exact subset_union_left
    | succ _ ih =>
      rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
      rcases ih hxy with hid₁ | ⟨hxB, hyB⟩ <;> rcases hVB hyz with hid₂ | ⟨hyB', hzB⟩
      · exact Or.inl ((SetRel.mem_id.mp hid₁).trans (SetRel.mem_id.mp hid₂))
      · rw [SetRel.mem_id.mp hid₁]; exact Or.inr ⟨hyB', hzB⟩
      · rw [← SetRel.mem_id.mp hid₂]; exact Or.inr ⟨hxB, hyB⟩
      · exact Or.inr ⟨hxB, hzB⟩
  exact (@isControlled_ofBornology_iff X (toBornology X) _).mpr ⟨B, hB, iUnion_subset hpow⟩

/-- The metric coarse space of any ultrametric pseudometric space is cellular. -/
theorem isCellularCoarse_ofPseudoMetricSpace_of_isUltrametricDist (X : Type*)
    [PseudoMetricSpace X] [IsUltrametricDist X] :
    @IsCellularCoarse X (ofPseudoMetricSpace X) :=
  (@isCellularCoarse_iff_isConnected_and_asymptoticDim_eq_zero X (ofPseudoMetricSpace X)).mpr
    ⟨isConnected_ofPseudoMetricSpace X,
      asymptoticDim_ofPseudoMetricSpace_of_isUltrametricDist⟩

variable (X) in
/-- A coarse space `X` is **ordinal** if it admits a coarse base well-ordered by inclusion. -/
def IsOrdinalCoarse [CoarseSpace X] : Prop :=
  ∃ ℬ : Set (SetRel X X), IsBase ℬ ∧
    (∀ E ∈ ℬ, ∀ F ∈ ℬ, E ⊆ F ∨ F ⊆ E) ∧
    WellFounded (fun E F : ℬ ↦ E.1 ⊂ F.1)

theorem isOrdinalCoarse_def [CoarseSpace X] :
    IsOrdinalCoarse X ↔
      ∃ ℬ : Set (SetRel X X), IsBase ℬ ∧
        (∀ E ∈ ℬ, ∀ F ∈ ℬ, E ⊆ F ∨ F ⊆ E) ∧
        WellFounded (fun E F : ℬ ↦ E.1 ⊂ F.1) := Iff.rfl

@[simp, grind =] theorem isOrdinalCoarse_iff [CoarseSpace X] :
    IsOrdinalCoarse X ↔
      ∃ ℬ : Set (SetRel X X), IsBase ℬ ∧
        (∀ E ∈ ℬ, ∀ F ∈ ℬ, E ⊆ F ∨ F ⊆ E) ∧
        WellFounded (fun E F : ℬ ↦ E.1 ⊂ F.1) := Iff.rfl

/-- Every linearly ordered type contains a cofinal subset that is well-ordered by `<`. -/
theorem exists_cofinal_wellFounded_subset (L : Type*) [LinearOrder L] :
    ∃ S : Set L, IsCofinal S ∧ WellFounded (fun a b : S ↦ a.1 < b.1) := by
  let S : Set L := {a : L | ∀ b : L, WellOrderingRel b a → b < a}
  refine ⟨S, isCofinal_setOfPred_imp_lt (α := L) WellOrderingRel, ?_⟩
  refine Subrelation.wf (r := fun a b : S ↦ WellOrderingRel a.1 b.1) ?_
    (InvImage.wf Subtype.val (inferInstance : WellFounded (WellOrderingRel : L → L → Prop)))
  intro a b hab
  rcases trichotomous_of WellOrderingRel a.1 b.1 with h | h | h
  · exact h
  · exact absurd h hab.ne
  · exact absurd (a.2 b.1 h) hab.asymm

/-- A coarse space is ordinal if and only if it admits a coarse base linearly ordered by
inclusion. -/
theorem isOrdinalCoarse_iff_exists_linear_isBase [CoarseSpace X] :
    IsOrdinalCoarse X ↔
      ∃ ℬ : Set (SetRel X X), IsBase ℬ ∧ ∀ E ∈ ℬ, ∀ F ∈ ℬ, E ⊆ F ∨ F ⊆ E := by
  refine ⟨fun ⟨ℬ, hℬ, hlin, _⟩ ↦ ⟨ℬ, hℬ, hlin⟩, fun ⟨ℬ, hℬ, hlin⟩ ↦ ?_⟩
  classical
  let lo : LinearOrder ℬ :=
    { le_total := fun a b ↦ hlin a.1 a.2 b.1 b.2
      toDecidableLE := Classical.decRel _
      toDecidableEq := Classical.decEq _
      toDecidableLT := Classical.decRel _ }
  obtain ⟨S, hScof, hSwf⟩ := exists_cofinal_wellFounded_subset ℬ
  let ℬ' : Set (SetRel X X) := Subtype.val '' S
  have hℬ'_base : IsBase ℬ' := by
    refine ⟨fun _ ⟨E, _, hEq⟩ ↦ hEq ▸ hℬ.isControlled E.2, fun E hE ↦ ?_⟩
    rcases hℬ.exists_subset hE with ⟨F, hFℬ, hEF⟩
    rcases hScof ⟨F, hFℬ⟩ with ⟨G, hGS, hFG⟩
    exact ⟨G.1, ⟨G, hGS, rfl⟩, hEF.trans hFG⟩
  refine ⟨ℬ', hℬ'_base, fun _ ⟨E₁, _, h₁⟩ _ ⟨E₂, _, h₂⟩ ↦ h₁ ▸ h₂ ▸ hlin E₁.1 E₁.2 E₂.1 E₂.2, ?_⟩
  have hpre : ∀ A : ℬ', ∃ E : S, E.1.1 = A.1 := fun A ↦
    let ⟨E, hES, hE⟩ := A.2; ⟨⟨E, hES⟩, hE⟩
  let e : ℬ' → S := fun A ↦ Classical.choose (hpre A)
  have he_eq : ∀ A : ℬ', (e A).1.1 = A.1 := fun A ↦ Classical.choose_spec (hpre A)
  exact (InvImage.wf e hSwf).mono fun {A B} hAB ↦ show (e A).1 < (e B).1 from by
    change (e A).1.1 ⊂ (e B).1.1
    rw [he_eq A, he_eq B]
    exact hAB

/-- If `X` is connected and admits a coarse base of *cellular* entourages linearly ordered by
inclusion, then `X` is both cellular and ordinal. -/
theorem isCellularCoarse_and_isOrdinalCoarse_of_exists_linear_cellular_isBase [CoarseSpace X]
    (hconn : IsConnected X)
    (h : ∃ ℬ : Set (SetRel X X), IsBase ℬ ∧ (∀ E ∈ ℬ, IsCellularEntourage E) ∧
      ∀ E ∈ ℬ, ∀ F ∈ ℬ, E ⊆ F ∨ F ⊆ E) :
    IsCellularCoarse X ∧ IsOrdinalCoarse X :=
  let ⟨ℬ, hℬ, hcell, hlin⟩ := h
  ⟨⟨hconn, ℬ, hℬ, hcell⟩, isOrdinalCoarse_iff_exists_linear_isBase.mpr ⟨ℬ, hℬ, hlin⟩⟩

/-- Every cellular ordinal coarse space admits a single coarse base that is both well-ordered by
inclusion and consists entirely of cellular entourages. -/
theorem exists_wellOrdered_cellular_isBase [CoarseSpace X] (hcell : IsCellularCoarse X)
    (hord : IsOrdinalCoarse X) :
    ∃ ℬ : Set (SetRel X X), IsBase ℬ ∧ (∀ E ∈ ℬ, IsCellularEntourage E) ∧
      (∀ E ∈ ℬ, ∀ F ∈ ℬ, E ⊆ F ∨ F ⊆ E) ∧ WellFounded (fun E F : ℬ ↦ E.1 ⊂ F.1) := by
  classical
  have _ : IsConnected X := hcell.isConnected
  have hasdim : asymptoticDim X = 0 :=
    (isCellularCoarse_iff_isConnected_and_asymptoticDim_eq_zero.mp hcell).2
  rw [asymptoticDim_eq_zero_iff_iUnion_relPow_isControlled] at hasdim
  obtain ⟨ℬ₀, hℬ₀, hlin₀, hwf₀⟩ := hord
  let ℬ : Set (SetRel X X) := relHull '' ℬ₀
  have hℬ_base : IsBase ℬ := by
    refine ⟨?_, fun E hE ↦ ?_⟩
    · rintro _ ⟨F, hF, rfl⟩
      exact hasdim _ (hℬ₀.isControlled hF).symm_refl_superset
        (isRefl_id_union_inv F) (isSymm_id_union_inv F)
    · rcases hℬ₀.exists_subset hE with ⟨F, hF, hEF⟩
      exact ⟨relHull F, ⟨F, hF, rfl⟩, hEF.trans (subset_relHull F)⟩
  have hℬ_cell : ∀ E ∈ ℬ, IsCellularEntourage E := by
    rintro _ ⟨F, hF, rfl⟩
    exact ⟨hℬ_base.isControlled ⟨F, hF, rfl⟩, relHull_equivalence F⟩
  have hℬ_lin : ∀ E ∈ ℬ, ∀ F ∈ ℬ, E ⊆ F ∨ F ⊆ E := by
    rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
    rcases hlin₀ F₁ hF₁ F₂ hF₂ with h₁₂ | h₂₁
    · exact Or.inl (relHull_mono h₁₂)
    · exact Or.inr (relHull_mono h₂₁)
  have hℬ_wf : WellFounded (fun E F : ℬ ↦ E.1 ⊂ F.1) := by
    refine ⟨fun E ↦ ?_⟩
    have hex : ∀ A : ℬ, ∃ F : ℬ₀, relHull F.1 = A.1 := fun A ↦
      let ⟨F, hF, hEq⟩ := A.2; ⟨⟨F, hF⟩, hEq⟩
    let pre : ℬ → ℬ₀ := fun A ↦ Classical.choose (hex A)
    have hpre : ∀ A : ℬ, relHull (pre A).1 = A.1 := fun A ↦ Classical.choose_spec (hex A)
    have hlt_pre : ∀ {A B : ℬ}, A.1 ⊂ B.1 → (pre A).1 ⊂ (pre B).1 := fun {A B} hAB ↦ by
      rcases hlin₀ (pre A).1 (pre A).2 (pre B).1 (pre B).2 with hle | hle
      · refine ssubset_iff_subset_ne.mpr ⟨hle, fun heq ↦ hAB.ne ?_⟩
        rw [← hpre A, ← hpre B, heq]
      · exact absurd (hAB.trans_subset (hpre B ▸ hpre A ▸ relHull_mono hle)) (ssubset_irrefl _)
    exact ((InvImage.wf pre hwf₀).mono fun {a b} h ↦ hlt_pre h).apply E
  exact ⟨ℬ, hℬ_base, hℬ_cell, hℬ_lin, hℬ_wf⟩

end CellularAndOrdinal

section RealOrdinalNote

/-- The Euclidean metric coarse space `(ℝ, ofPseudoMetricSpace ℝ)` has a well-ordered base
`{ {(x, y) | dist x y ≤ n} | n : ℕ }` and is therefore an ordinal coarse space. -/
theorem isOrdinalCoarse_ofPseudoMetricSpace_real :
    @IsOrdinalCoarse ℝ (ofPseudoMetricSpace ℝ) := by
  refine (@isOrdinalCoarse_iff_exists_linear_isBase ℝ (ofPseudoMetricSpace ℝ)).mpr
    ⟨Set.range fun n : ℕ ↦ {p : ℝ × ℝ | dist p.1 p.2 ≤ (n : ℝ)}, isBase_range_dist_nat, ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  rcases le_total m n with hmn | hnm
  · exact Or.inl fun p hp ↦ show dist p.1 p.2 ≤ (n : ℝ) from
      le_trans hp (Nat.cast_le.mpr hmn)
  · exact Or.inr fun p hp ↦ show dist p.1 p.2 ≤ (m : ℝ) from
      le_trans hp (Nat.cast_le.mpr hnm)

/-- The Euclidean metric coarse space `(ℝ, ofPseudoMetricSpace ℝ)` admits a linearly ordered
(in fact well-ordered) base yet is not cellular, since `asdim ℝ = 1 ≠ 0`. -/
theorem not_isCellularCoarse_ofPseudoMetricSpace_real :
    ¬ @IsCellularCoarse ℝ (ofPseudoMetricSpace ℝ) := fun h ↦ by
  have hasdim := (@isCellularCoarse_iff_isConnected_and_asymptoticDim_eq_zero ℝ
    (ofPseudoMetricSpace ℝ)).mp h |>.2
  rw [asymptoticDim_ofPseudoMetricSpace_real] at hasdim
  exact one_ne_zero hasdim

end RealOrdinalNote

section Witnesses

/-- Positive witness: `(ℕ, @ofBornology ℕ ⊥)` is a cellular coarse space. -/
theorem isCellularCoarse_ofBornology_bot_nat : @IsCellularCoarse ℕ (@ofBornology ℕ ⊥) :=
  @IsDiscreteCoarse.isCellularCoarse ℕ (@ofBornology ℕ ⊥) isDiscreteCoarse_ofBornology_bot_nat

/-- Positive witness: `(ℕ, @ofBornology ℕ ⊥)` is an ordinal coarse space, witnessed by the
linearly ordered base `{ SetRel.id ∪ Set.Iic n ×ˢ Set.Iic n | n : ℕ }`. -/
theorem isOrdinalCoarse_ofBornology_bot_nat : @IsOrdinalCoarse ℕ (@ofBornology ℕ ⊥) := by
  refine (@isOrdinalCoarse_iff_exists_linear_isBase ℕ (@ofBornology ℕ ⊥)).mpr
    ⟨Set.range fun n : ℕ ↦ SetRel.id ∪ Set.Iic n ×ˢ Set.Iic n, ⟨?_, fun E hE ↦ ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (@isControlled_ofBornology_iff ℕ ⊥ _).mpr
      ⟨Set.Iic n, (@Bornology.isBounded_bot_iff ℕ (Set.Iic n)).mpr (Set.finite_Iic n),
        Subset.rfl⟩
  · rcases (@isControlled_ofBornology_iff ℕ ⊥ E).mp hE with ⟨B, hB, hEB⟩
    obtain ⟨n, hn⟩ := ((@Bornology.isBounded_bot_iff ℕ B).mp hB).bddAbove
    exact ⟨SetRel.id ∪ Set.Iic n ×ˢ Set.Iic n, ⟨n, rfl⟩,
      hEB.trans (union_subset_union_right SetRel.id (prod_mono hn hn))⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rcases le_total m n with hmn | hnm
    · exact Or.inl (union_subset_union_right SetRel.id
        (prod_mono (Set.Iic_subset_Iic.mpr hmn) (Set.Iic_subset_Iic.mpr hmn)))
    · exact Or.inr (union_subset_union_right SetRel.id
        (prod_mono (Set.Iic_subset_Iic.mpr hnm) (Set.Iic_subset_Iic.mpr hnm)))

end Witnesses

end Papers.arxiv_2102_02053

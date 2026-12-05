module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miltiadis Karamanlis, "Simplices and
   Regular Polygonal Tori in Euclidean Ramsey Theory", arXiv:2105.07689 (v3),
   https://arxiv.org/abs/2105.07689 (DOI: https://doi.org/10.37236/10944). Original paper
   copyright (c) 2021-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Regular.Basic

/-!
# Isometric Embeddings, Simplices, and Regular Simplices

Foundational definitions and APIs for Euclidean isometric embeddings (`EmbedsInto`), finite
affinely independent sets (`IsSimplexSet`), regular simplices (`IsRegularSimplexSet`), and
standard scaled regular simplices (`standardRegularSimplexVerts`, `standardRegularSimplexSet`).

## Main declarations

* `Papers.arxiv_2105_07689.EmbedsInto`, `Papers.arxiv_2105_07689.embedsInto_def`,
  `Papers.arxiv_2105_07689.embedsInto_iff_exists_map`,
  `Papers.arxiv_2105_07689.embedsInto_iff_norm`,
  `Papers.arxiv_2105_07689.embedsInto_refl`, `Papers.arxiv_2105_07689.EmbedsInto.trans`,
  `Papers.arxiv_2105_07689.EmbedsInto.mono`, `Papers.arxiv_2105_07689.embedsInto_empty`,
  `Papers.arxiv_2105_07689.embedsInto_of_subsingleton`,
  `Papers.arxiv_2105_07689.EmbedsInto.isometryEquiv_left`,
  `Papers.arxiv_2105_07689.EmbedsInto.isometryEquiv_right`.
* `Papers.arxiv_2105_07689.IsSimplexSet`, `Papers.arxiv_2105_07689.isSimplexSet_def`,
  `Papers.arxiv_2105_07689.isSimplexSet_iff`,
  `Papers.arxiv_2105_07689.IsSimplexSet.finite`,
  `Papers.arxiv_2105_07689.IsSimplexSet.affineIndependent`,
  `Papers.arxiv_2105_07689.isSimplexSet_empty`,
  `Papers.arxiv_2105_07689.isSimplexSet_singleton`,
  `Papers.arxiv_2105_07689.IsSimplexSet.mono`,
  `Papers.arxiv_2105_07689.isSimplexSet_iff_exists_fin`,
  `Papers.arxiv_2105_07689.IsSimplexSet.exists_fin_equiv`,
  `Papers.arxiv_2105_07689.simplex_isSimplexSet_range`,
  `Papers.arxiv_2105_07689.IsSimplexSet.exists_simplex`,
  `Papers.arxiv_2105_07689.norm_sum_smul_sq_eq_half_sum_dist_sq`,
  `Papers.arxiv_2105_07689.affineIndependent_of_dist_eq`,
  `Papers.arxiv_2105_07689.isSimplexSet_of_equiv_dist`.
* `Papers.arxiv_2105_07689.IsRegularSimplexSet`,
  `Papers.arxiv_2105_07689.isRegularSimplexSet_def`,
  `Papers.arxiv_2105_07689.isRegularSimplexSet_iff`,
  `Papers.arxiv_2105_07689.IsRegularSimplexSet.isSimplexSet`,
  `Papers.arxiv_2105_07689.IsRegularSimplexSet.exists_pos_dist_eq`,
  `Papers.arxiv_2105_07689.isRegularSimplexSet_of_equilateral`,
  `Papers.arxiv_2105_07689.isRegularSimplexSet_of_pairwise_dist_eq`,
  `Papers.arxiv_2105_07689.standardRegularSimplexVerts`,
  `Papers.arxiv_2105_07689.standardRegularSimplexSet`,
  `Papers.arxiv_2105_07689.dist_standardRegularSimplexVerts`,
  `Papers.arxiv_2105_07689.affineIndependent_standardRegularSimplexVerts`,
  `Papers.arxiv_2105_07689.isRegularSimplexSet_standardRegularSimplexSet`,
  `Papers.arxiv_2105_07689.ncard_standardRegularSimplexSet`.
* Sanity-check benchmarks: `Papers.arxiv_2105_07689.not_isSimplexSet_collinear_three`,
  `Papers.arxiv_2105_07689.isSimplexSet_rightTriangle_not_isRegularSimplexSet`.

## Source correspondence

* `arXiv:2105.07689`
  `Simplices_and_Regular_Polygonal_Tori_in_Euclidean_Ramsey_Theory_ArXiv_v3.tex` (lines 82–88):
  - Section 1, line 82 (simplices): `Papers.arxiv_2105_07689.IsSimplexSet`.
  - Section 1, footnote 2, line 86 (isometric embedding): `Papers.arxiv_2105_07689.EmbedsInto`.

## Formalization notes

None.
-/

public section

open scoped Real InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2105_07689

/-! ### Section 1: Isometric Embeddings (`EmbedsInto`) -/

section EmbedsInto

variable {E F G : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]

/-- A subset `X ⊆ E` isometrically embeds into `Y ⊆ F` if there exists an isometry `X → Y`. -/
def EmbedsInto (X : Set E) (Y : Set F) : Prop :=
  ∃ f : X → Y, Isometry f

/-- Definitional expansion of `Papers.arxiv_2105_07689.EmbedsInto`. -/
theorem embedsInto_def (X : Set E) (Y : Set F) :
    EmbedsInto X Y ↔ ∃ f : X → Y, Isometry f := Iff.rfl

/-- Coordinate-free distance characterization of `Papers.arxiv_2105_07689.EmbedsInto`. -/
theorem embedsInto_iff_exists_map (X : Set E) (Y : Set F) :
    EmbedsInto X Y ↔
      ∃ f : X → Y, ∀ x x' : X, dist (f x : F) (f x' : F) = dist (x : E) (x' : E) := by
  simp only [embedsInto_def, isometry_iff_dist_eq]
  rfl

/-- Norm characterization of `Papers.arxiv_2105_07689.EmbedsInto` in seminormed groups. -/
theorem embedsInto_iff_norm {E' F' : Type*} [SeminormedAddCommGroup E']
    [SeminormedAddCommGroup F'] (X : Set E') (Y : Set F') :
    EmbedsInto X Y ↔
      ∃ f : X → Y, ∀ x x' : X, ‖(f x : F') - (f x' : F')‖ = ‖(x : E') - (x' : E')‖ := by
  simp only [embedsInto_iff_exists_map, dist_eq_norm]

/-- Every set embeds into itself via the identity map. -/
@[simp] theorem embedsInto_refl (X : Set E) : EmbedsInto X X :=
  ⟨id, isometry_id⟩

/-- Isometric embeddability is transitive. -/
theorem EmbedsInto.trans {X : Set E} {Y : Set F} {Z : Set G}
    (hXY : EmbedsInto X Y) (hYZ : EmbedsInto Y Z) : EmbedsInto X Z := by
  rcases hXY with ⟨f, hf⟩
  rcases hYZ with ⟨g, hg⟩
  exact ⟨g ∘ f, hg.comp hf⟩

/-- Isometric embeddability is contravariant in the source and covariant in the target. -/
theorem EmbedsInto.mono {X X' : Set E} {Y Y' : Set F}
    (hXY : EmbedsInto X Y) (hX : X' ⊆ X) (hY : Y ⊆ Y') : EmbedsInto X' Y' := by
  rcases (embedsInto_iff_exists_map X Y).mp hXY with ⟨f, hf⟩
  refine (embedsInto_iff_exists_map X' Y').mpr
    ⟨fun x ↦ ⟨(f ⟨x.1, hX x.2⟩ : F), hY (f ⟨x.1, hX x.2⟩).2⟩, ?_⟩
  intro x x'
  exact hf ⟨x.1, hX x.2⟩ ⟨x'.1, hX x'.2⟩

/-- The empty set embeds into every set. -/
@[simp] theorem embedsInto_empty (Y : Set F) : EmbedsInto (∅ : Set E) Y :=
  ⟨fun x ↦ False.elim x.2, fun x ↦ False.elim x.2⟩

/-- Any subsingleton set embeds into any nonempty set. -/
theorem embedsInto_of_subsingleton {X : Set E} {Y : Set F}
    (hX : X.Subsingleton) (hY : Y.Nonempty) : EmbedsInto X Y := by
  rcases hY with ⟨y₀, hy₀⟩
  refine (embedsInto_iff_exists_map X Y).mpr ⟨fun _ ↦ ⟨y₀, hy₀⟩, fun x x' ↦ ?_⟩
  have hxx' : (x : E) = (x' : E) := hX x.2 x'.2
  simp [hxx']

/-- Applying an `IsometryEquiv` to the source set preserves `EmbedsInto`. -/
theorem EmbedsInto.isometryEquiv_left {E' : Type*} [PseudoMetricSpace E']
    {X : Set E} {Y : Set F} (h : EmbedsInto X Y) (e : E ≃ᵢ E') : EmbedsInto (e '' X) Y := by
  rcases (embedsInto_iff_exists_map X Y).mp h with ⟨f, hf⟩
  refine (embedsInto_iff_exists_map (e '' X) Y).mpr ?_
  refine ⟨fun x ↦ f ⟨e.symm x.1, by
    rcases x.2 with ⟨a, ha, hax⟩; rwa [← hax, e.symm_apply_apply]⟩, ?_⟩
  intro x x'
  rw [hf, e.symm.dist_eq]

/-- Applying an `IsometryEquiv` to the target set preserves `EmbedsInto`. -/
theorem EmbedsInto.isometryEquiv_right {F' : Type*} [PseudoMetricSpace F']
    {X : Set E} {Y : Set F} (h : EmbedsInto X Y) (e : F ≃ᵢ F') : EmbedsInto X (e '' Y) := by
  rcases (embedsInto_iff_exists_map X Y).mp h with ⟨f, hf⟩
  refine (embedsInto_iff_exists_map X (e '' Y)).mpr ?_
  refine ⟨fun x ↦ ⟨e (f x).1, Set.mem_image_of_mem e (f x).2⟩, fun x x' ↦ ?_⟩
  rw [e.dist_eq, hf]

end EmbedsInto

/-! ### Section 2: Simplices and Regular Simplices -/

section Simplices

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- A set `X ⊆ P` is a simplex if it is finite and its points are affinely independent
over `ℝ`. -/
def IsSimplexSet (X : Set P) : Prop :=
  X.Finite ∧ AffineIndependent ℝ ((↑) : X → P)

/-- Definitional equality for `Papers.arxiv_2105_07689.IsSimplexSet`. -/
theorem isSimplexSet_def (X : Set P) :
    IsSimplexSet X = (X.Finite ∧ AffineIndependent ℝ ((↑) : X → P)) := by rfl

/-- Characterization of `Papers.arxiv_2105_07689.IsSimplexSet`. -/
@[grind =] theorem isSimplexSet_iff {X : Set P} :
    IsSimplexSet X ↔ X.Finite ∧ AffineIndependent ℝ ((↑) : X → P) := Iff.rfl

/-- Every simplex set is finite. -/
theorem IsSimplexSet.finite {X : Set P} (h : IsSimplexSet X) : X.Finite := h.1

/-- The points of a simplex set are affinely independent over `ℝ`. -/
theorem IsSimplexSet.affineIndependent {X : Set P} (h : IsSimplexSet X) :
    AffineIndependent ℝ ((↑) : X → P) := h.2

/-- The empty set is a simplex set. -/
@[simp] theorem isSimplexSet_empty : IsSimplexSet (∅ : Set P) :=
  ⟨Set.finite_empty, affineIndependent_empty_type ℝ ((↑) : (∅ : Set P) → P)⟩

/-- Every singleton set is a simplex set. -/
@[simp] theorem isSimplexSet_singleton (x : P) : IsSimplexSet ({x} : Set P) :=
  ⟨Set.finite_singleton x, affineIndependent_of_subsingleton ℝ ((↑) : ({x} : Set P) → P)⟩

/-- Every subset of a simplex set is a simplex set. -/
theorem IsSimplexSet.mono {X Y : Set P} (hY : IsSimplexSet Y) (hXY : X ⊆ Y) :
    IsSimplexSet X :=
  ⟨hY.finite.subset hXY,
    hY.affineIndependent.comp_embedding ⟨Set.inclusion hXY, Set.inclusion_injective hXY⟩⟩

/-- A set is a simplex set iff it is the range of an affinely independent `Fin n`-indexed
family. -/
theorem isSimplexSet_iff_exists_fin {X : Set P} :
    IsSimplexSet X ↔
      ∃ (n : ℕ) (p : Fin n → P), AffineIndependent ℝ p ∧ X = Set.range p := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · classical
    have : Fintype X := h.finite.fintype
    let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
    refine ⟨Fintype.card X, fun i ↦ (e i : P), ?_, ?_⟩
    · exact (affineIndependent_equiv e).mpr h.affineIndependent
    · ext x
      simp only [Set.mem_range]
      exact ⟨fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩, fun ⟨i, hi⟩ ↦ hi ▸ (e i).2⟩
  · rintro ⟨n, p, hp, rfl⟩
    exact ⟨Set.finite_range p, hp.range⟩

/-- Any simplex set `X` admits an affinely independent enumeration `Fin X.ncard ≃ X`. -/
theorem IsSimplexSet.exists_fin_equiv {X : Set P} (h : IsSimplexSet X) :
    ∃ e : Fin X.ncard ≃ X, AffineIndependent ℝ (fun i ↦ (e i : P)) := by
  classical
  have : Fintype X := h.finite.fintype
  have hcard : Fintype.card X = X.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let e : Fin X.ncard ≃ X := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨e, (affineIndependent_equiv e).mpr h.affineIndependent⟩

/-- Any nonempty simplex set `X` is the vertex range of an `Affine.Simplex ℝ P (X.ncard - 1)`. -/
theorem IsSimplexSet.exists_simplex {X : Set P} (h : IsSimplexSet X) (hne : X.Nonempty) :
    ∃ s : Affine.Simplex ℝ P (X.ncard - 1), Set.range s.points = X := by
  have hpos : 0 < X.ncard := (Set.ncard_pos h.finite).mpr hne
  obtain ⟨e, he⟩ := h.exists_fin_equiv
  let c : Fin (X.ncard - 1 + 1) ≃ Fin X.ncard := finCongr (Nat.sub_add_cancel hpos)
  let e' : Fin (X.ncard - 1 + 1) ≃ X := c.trans e
  have hind : AffineIndependent ℝ (fun i ↦ (e' i : P)) := by
    exact (affineIndependent_equiv c).mpr he
  refine ⟨⟨fun i ↦ (e' i : P), hind⟩, ?_⟩
  ext x
  simp only [Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e' i).2, fun hx ↦ ⟨e'.symm ⟨x, hx⟩, by simp⟩⟩

/-- The range of vertices of any `Affine.Simplex ℝ P n` is a simplex set. -/
theorem simplex_isSimplexSet_range {n : ℕ} (s : Affine.Simplex ℝ P n) :
    IsSimplexSet (Set.range s.points) :=
  ⟨Set.finite_range s.points, s.independent.range⟩

end Simplices

section IsometricAffineIndependence

/-- Norm squared of a zero-sum linear combination in a real inner product space expressed via
pairwise squared distances. -/
theorem norm_sum_smul_sq_eq_half_sum_dist_sq {E ι : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (x : ι → E) {c : ι → ℝ} (hc : ∑ i, c i = 0) :
    ‖∑ i, c i • x i‖ ^ 2 = -(2⁻¹) * ∑ i, ∑ j, c i * c j * dist (x i) (x j) ^ 2 := by
  have hinner : ‖∑ i, c i • x i‖ ^ 2 = ∑ i, ∑ j, c i * c j * ⟪x i, x j⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hdist_sum : ∑ i, ∑ j, c i * c j * dist (x i) (x j) ^ 2 =
      -2 * ∑ i, ∑ j, c i * c j * ⟪x i, x j⟫_ℝ := by
    have hpt : ∀ i j, c i * c j * dist (x i) (x j) ^ 2 =
        c i * c j * ‖x i‖ ^ 2 - 2 * (c i * c j * ⟪x i, x j⟫_ℝ) + c i * c j * ‖x j‖ ^ 2 := by
      intro i j
      rw [dist_eq_norm, norm_sub_sq_real]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : (∑ i, ∑ j, c i * c j * ‖x i‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [show (∑ j, c i * c j * ‖x i‖ ^ 2) = (c i * ‖x i‖ ^ 2) * ∑ j, c j by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring, hc, mul_zero]
    have h3 : (∑ i, ∑ j, c i * c j * ‖x j‖ ^ 2) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [show (∑ i, c i * c j * ‖x j‖ ^ 2) = (∑ i, c i) * (c j * ‖x j‖ ^ 2) by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring, hc, zero_mul]
    rw [h1, h3, zero_sub, add_zero]
    ring
  rw [hinner, hdist_sum]
  ring

private lemma weightedVSub_norm_sq_eq {E P ι : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [PseudoMetricSpace P]
    [NormedAddTorsor E P] (s : Finset ι) (x : ι → P) {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 0) :
    ‖s.weightedVSub x w‖ ^ 2 =
      -(2⁻¹) * ∑ i ∈ s, ∑ j ∈ s, w i * w j * dist (x i) (x j) ^ 2 := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨i₀, _⟩ := hs
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero s w x hw (x i₀),
      Finset.weightedVSubOfPoint_apply]
    have hw' : ∑ i : s, w i = 0 := (Finset.sum_coe_sort s w).trans hw
    have hsum : (∑ i ∈ s, w i • (x i -ᵥ x i₀)) = ∑ i : s, w i • (x i -ᵥ x i₀) := by
      symm; exact Finset.sum_coe_sort s (fun i ↦ w i • (x i -ᵥ x i₀))
    rw [hsum, norm_sum_smul_sq_eq_half_sum_dist_sq (fun i : s ↦ x i -ᵥ x i₀) hw']
    congr 1
    have hdist : ∀ i j : s, dist (x i -ᵥ x i₀) (x j -ᵥ x i₀) = dist (x i) (x j) := by
      intro i j
      rw [dist_eq_norm, vsub_sub_vsub_cancel_right, NormedAddTorsor.dist_eq_norm']
    simp_rw [hdist]
    rw [Finset.sum_coe_sort s (fun i ↦ ∑ j : s, w i * w j * dist (x i) (x j) ^ 2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_coe_sort s (fun j ↦ w i * w j * dist (x i) (x j) ^ 2)
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    simp

/-- Distance-preserving maps preserve affine independence in real inner product torsors. -/
theorem affineIndependent_of_dist_eq {E P F Q ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [PseudoMetricSpace P] [NormedAddTorsor E P]
    [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] [PseudoMetricSpace Q]
    [NormedAddTorsor F Q] {x : ι → P} {y : ι → Q} (hx : AffineIndependent ℝ x)
    (hdist : ∀ i j, dist (y i) (y j) = dist (x i) (x j)) :
    AffineIndependent ℝ y := by
  intro s w hw hy i hi
  have hnorm_y : ‖s.weightedVSub y w‖ ^ 2 = 0 := by rw [hy, norm_zero, sq, mul_zero]
  have hnorm_x : ‖s.weightedVSub x w‖ ^ 2 = 0 := by
    rw [weightedVSub_norm_sq_eq s x hw]
    simp_rw [← hdist]
    rw [← weightedVSub_norm_sq_eq s y hw, hnorm_y]
  have hwx : s.weightedVSub x w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_x)
  exact hx s w hw hwx i hi

/-- A finite set in bijection with a simplex set via a distance-preserving map is a simplex set. -/
theorem isSimplexSet_of_equiv_dist {E P F Q : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [PseudoMetricSpace P] [NormedAddTorsor E P]
    [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] [PseudoMetricSpace Q]
    [NormedAddTorsor F Q] {X : Set P} {Y : Set Q} (hX : IsSimplexSet X) (hY : Y.Finite)
    (e : X ≃ Y)
    (hdist : ∀ a b : X, dist (e a : Q) (e b : Q) = dist (a : P) (b : P)) :
    IsSimplexSet Y := by
  refine ⟨hY, ?_⟩
  have hcomp : AffineIndependent ℝ (fun a : X ↦ (e a : Q)) :=
    affineIndependent_of_dist_eq hX.affineIndependent hdist
  exact (affineIndependent_equiv e).mp hcomp

end IsometricAffineIndependence

section RegularSimplex

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace P] [NormedAddTorsor E P]

/-- A set `X ⊆ P` is a regular simplex if it is a simplex set with all pairwise distinct distances
equal to a single constant. -/
def IsRegularSimplexSet (X : Set P) : Prop :=
  IsSimplexSet X ∧ ∃ α : ℝ, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = α

/-- Definitional equality for `Papers.arxiv_2105_07689.IsRegularSimplexSet`. -/
theorem isRegularSimplexSet_def (X : Set P) :
    IsRegularSimplexSet X =
      (IsSimplexSet X ∧ ∃ α : ℝ, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = α) := by rfl

/-- Characterization of `Papers.arxiv_2105_07689.IsRegularSimplexSet`. -/
@[grind =] theorem isRegularSimplexSet_iff {X : Set P} :
    IsRegularSimplexSet X ↔
      IsSimplexSet X ∧ ∃ α : ℝ, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = α := Iff.rfl

/-- Every regular simplex set is a simplex set. -/
theorem IsRegularSimplexSet.isSimplexSet {X : Set P} (h : IsRegularSimplexSet X) :
    IsSimplexSet X := h.1

/-- A regular simplex set of cardinality at least `2` has strictly positive edge length. -/
theorem IsRegularSimplexSet.exists_pos_dist_eq {X : Set P}
    (h : IsRegularSimplexSet X) (hcard : 2 ≤ X.ncard) :
    ∃ α > 0, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = α := by
  rcases h.2 with ⟨α, hα⟩
  have h1 : 1 < X.ncard := by omega
  obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff h.isSimplexSet.finite).mp h1
  have hpos : 0 < α := by
    rw [← hα x hx y hy hxy]
    exact dist_pos.mpr hxy
  exact ⟨α, hpos, hα⟩

/-- The vertex range of an equilateral `Affine.Simplex` is a regular simplex set. -/
theorem isRegularSimplexSet_of_equilateral {n : ℕ} {s : Affine.Simplex ℝ P n}
    (hs : s.Equilateral) : IsRegularSimplexSet (Set.range s.points) := by
  refine ⟨simplex_isSimplexSet_range s, ?_⟩
  rcases hs with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  exact hr i j (fun h ↦ hij (congrArg s.points h))

/-- Any finite set with all pairwise distinct distances equal to a positive constant `α > 0`
is automatically a regular simplex set. -/
theorem isRegularSimplexSet_of_pairwise_dist_eq {X : Set P} (hfin : X.Finite)
    {α : ℝ} (hα : 0 < α) (hdist : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = α) :
    IsRegularSimplexSet X := by
  refine ⟨⟨hfin, ?_⟩, α, hdist⟩
  classical
  intro s w hw hsum i hi
  have hnorm : ‖s.weightedVSub ((↑) : X → P) w‖ ^ 2 = 0 := by
    rw [hsum, norm_zero, sq, mul_zero]
  rw [weightedVSub_norm_sq_eq s ((↑) : X → P) hw] at hnorm
  have hterm : ∀ a b : X,
      w a * w b * dist (a : P) (b : P) ^ 2 =
        w a * w b * α ^ 2 - (if a = b then α ^ 2 * w a ^ 2 else 0) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp; ring
    · have hab' : (a : P) ≠ (b : P) := fun h ↦ hab (Subtype.ext h)
      simp [hab, hdist a.1 a.2 b.1 b.2 hab']
  have hsum_eq : (∑ a ∈ s, ∑ b ∈ s, w a * w b * dist (a : P) (b : P) ^ 2) =
      -(α ^ 2 * ∑ a ∈ s, w a ^ 2) := by
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hzero : (∑ a ∈ s, ∑ b ∈ s, w a * w b * α ^ 2) = 0 := by
      have hsub : ∀ a ∈ s, (∑ b ∈ s, w a * w b * α ^ 2) = (w a * α ^ 2) * ∑ b ∈ s, w b := by
        intro a _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [Finset.sum_congr rfl hsub]
      simp [hw]
    have hdiag : (∑ a ∈ s, ∑ b ∈ s, (if a = b then α ^ 2 * w a ^ 2 else 0)) =
        α ^ 2 * ∑ a ∈ s, w a ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.sum_ite_eq s a (fun _ ↦ α ^ 2 * w a ^ 2)]
      simp [ha]
    rw [hzero, hdiag, zero_sub]
  rw [hsum_eq] at hnorm
  have hcoeff : 0 < 2⁻¹ * α ^ 2 := by positivity
  have hsq_sum : ∑ a ∈ s, w a ^ 2 = 0 := by
    have : (2⁻¹ * α ^ 2) * ∑ a ∈ s, w a ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hcoeff.ne'
  have hsq : w i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ sq_nonneg (w a)).mp hsq_sum i hi
  exact sq_eq_zero_iff.mp hsq

end RegularSimplex

section StandardRegularSimplex

/-- Vertices of the standard regular `(n - 1)`-simplex in `EuclideanSpace ℝ (Fin n)` with pairwise
distance `a` (for `0 ≤ a`), given by `(a / √2) • e_i`. -/
noncomputable def standardRegularSimplexVerts (n : ℕ) (a : ℝ) :
    Fin n → EuclideanSpace ℝ (Fin n) :=
  fun i ↦ (a / Real.sqrt 2) • EuclideanSpace.single i (1 : ℝ)

/-- Definitional expansion of `Papers.arxiv_2105_07689.standardRegularSimplexVerts`. -/
theorem standardRegularSimplexVerts_def (n : ℕ) (a : ℝ) :
    standardRegularSimplexVerts n a =
      fun i ↦ (a / Real.sqrt 2) • EuclideanSpace.single i (1 : ℝ) := by rfl

/-- Evaluation of `Papers.arxiv_2105_07689.standardRegularSimplexVerts` at vertex index `i`. -/
@[simp, grind =] theorem standardRegularSimplexVerts_apply (n : ℕ) (a : ℝ) (i : Fin n) :
    standardRegularSimplexVerts n a i = (a / Real.sqrt 2) • EuclideanSpace.single i (1 : ℝ) := by
  rfl

/-- Set of vertices of the standard scaled regular simplex in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def standardRegularSimplexSet (n : ℕ) (a : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range (standardRegularSimplexVerts n a)

/-- Definitional expansion of `Papers.arxiv_2105_07689.standardRegularSimplexSet`. -/
theorem standardRegularSimplexSet_def (n : ℕ) (a : ℝ) :
    standardRegularSimplexSet n a = Set.range (standardRegularSimplexVerts n a) := by rfl

/-- Membership criterion for `Papers.arxiv_2105_07689.standardRegularSimplexSet`. -/
@[simp, grind =] theorem mem_standardRegularSimplexSet_iff {n : ℕ} {a : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ standardRegularSimplexSet n a ↔ ∃ i : Fin n, standardRegularSimplexVerts n a i = x :=
  Set.mem_range

/-- Pairwise distance between distinct vertices of `standardRegularSimplexVerts n a`
(`0 ≤ a`). -/
theorem dist_standardRegularSimplexVerts {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {i j : Fin n} (hij : i ≠ j) :
    dist (standardRegularSimplexVerts n a i) (standardRegularSimplexVerts n a j) = a := by
  classical
  have hon : Orthonormal ℝ (fun k : Fin n ↦ EuclideanSpace.single k (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  rw [standardRegularSimplexVerts_apply, standardRegularSimplexVerts_apply, dist_eq_norm,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hnorm_sq :
      ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, hon.1 i, hon.1 j, hon.2 hij]
    ring
  have hnorm : ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ =
      Real.sqrt 2 :=
    ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr hnorm_sq.symm).symm
  rw [hnorm]
  field_simp

/-- The standard scaled simplex vertices are affinely independent whenever `0 < a`. -/
theorem affineIndependent_standardRegularSimplexVerts {n : ℕ} {a : ℝ} (ha : 0 < a) :
    AffineIndependent ℝ (standardRegularSimplexVerts n a) := by
  have hon : Orthonormal ℝ (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  have hc : a / Real.sqrt 2 ≠ 0 := by positivity
  have hlin : LinearIndependent ℝ (standardRegularSimplexVerts n a) := by
    rw [standardRegularSimplexVerts_def]
    exact hon.linearIndependent.units_smul (fun _ ↦ Units.mk0 (a / Real.sqrt 2) hc)
  exact hlin.affineIndependent

/-- For `0 < a`, `standardRegularSimplexSet n a` is a regular simplex set. -/
theorem isRegularSimplexSet_standardRegularSimplexSet (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IsRegularSimplexSet (standardRegularSimplexSet n a) := by
  refine ⟨⟨Set.finite_range _, (affineIndependent_standardRegularSimplexVerts ha).range⟩, a, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  exact dist_standardRegularSimplexVerts ha.le (fun h ↦ hij (congrArg _ h))

/-- For `0 < a`, `standardRegularSimplexSet n a` has cardinality `n`. -/
theorem ncard_standardRegularSimplexSet (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (standardRegularSimplexSet n a).ncard = n := by
  rw [standardRegularSimplexSet_def,
    Set.ncard_range_of_injective (affineIndependent_standardRegularSimplexVerts ha).injective,
    Nat.card_fin]

end StandardRegularSimplex

/-! ### Section 3: Simplex Sanity-Check Benchmarks -/

section Benchmarks

/-- Negative benchmark: three collinear points in `ℝ²` do not form a simplex set. -/
theorem not_isSimplexSet_collinear_three :
    ¬ IsSimplexSet
      ({(!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), !₂[1, 0], !₂[2, 0]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  intro h
  let p0 : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let p2 : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {p0, p1, p2}
  have hp0 : p0 ∈ X := by simp [X]
  have hp1 : p1 ∈ X := by simp [X]
  have hp2 : p2 ∈ X := by simp [X]
  have h01 : (⟨p0, hp0⟩ : X) ≠ ⟨p1, hp1⟩ := by
    intro h_eq
    have := congrArg (fun z : X ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) h_eq
    simp [p0, p1] at this
  have h02 : (⟨p0, hp0⟩ : X) ≠ ⟨p2, hp2⟩ := by
    intro h_eq
    have := congrArg (fun z : X ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) h_eq
    simp [p0, p2] at this
  have h12 : (⟨p1, hp1⟩ : X) ≠ ⟨p2, hp2⟩ := by
    intro h_eq
    have := congrArg (fun z : X ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) h_eq
    simp [p1, p2] at this
  let s : Finset X := {⟨p0, hp0⟩, ⟨p1, hp1⟩, ⟨p2, hp2⟩}
  let w : X → ℝ := fun z ↦
    if z = ⟨p0, hp0⟩ then 1
    else if z = ⟨p1, hp1⟩ then -2
    else if z = ⟨p2, hp2⟩ then 1
    else 0
  have hw_sum : ∑ z ∈ s, w z = 0 := by
    rw [Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simp [w, h01.symm, h02.symm, h12.symm]
    norm_num
  have hcomb : s.weightedVSub ((↑) : X → EuclideanSpace ℝ (Fin 2)) w = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero s w _ hw_sum 0,
      Finset.weightedVSubOfPoint_apply,
      Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    ext k
    fin_cases k <;>
      simp [w, p0, p1, p2, h01.symm, h02.symm, h12.symm]
  have hzero := h.affineIndependent s w hw_sum hcomb ⟨p0, hp0⟩ (by simp [s])
  simp [w] at hzero

/-- Separating benchmark: a right triangle with legs `1` and `2` is a simplex set, yet is not a
regular simplex set. -/
theorem isSimplexSet_rightTriangle_not_isRegularSimplexSet :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {(!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), !₂[1, 0], !₂[0, 2]}
    IsSimplexSet X ∧ ¬ IsRegularSimplexSet X := by
  classical
  let p0 : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let p2 : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {p0, p1, p2}
  have hp0 : p0 ∈ X := by simp [X]
  have hp1 : p1 ∈ X := by simp [X]
  have hp2 : p2 ∈ X := by simp [X]
  have h01 : p0 ≠ p1 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [p0, p1] at this
  have h02 : p0 ≠ p2 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    simp [p0, p2] at this
  have hsim : IsSimplexSet X := by
    have hind : AffineIndependent ℝ ![p0, p1, p2] := by
      rw [affineIndependent_iff_of_fintype]
      intro w hw hsum i
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw 0,
        Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three] at hsum
      rw [Fin.sum_univ_three] at hw
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hsum
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hsum
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, vsub_eq_sub, sub_zero,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, p0, p1, p2,
        Fin.isValue] at h0 h1
      have hw0 : w 0 = 0 := by linarith
      have hw1 : w 1 = 0 := by linarith
      have hw2 : w 2 = 0 := by linarith
      fin_cases i <;> assumption
    have hrange : X = Set.range ![p0, p1, p2] := by
      ext z
      simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
      tauto
    rw [hrange]
    exact ⟨Set.finite_range _, hind.range⟩
  refine ⟨hsim, fun hreg ↦ ?_⟩
  rcases hreg.2 with ⟨α, hα⟩
  have d01 : dist p0 p1 = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [p0, p1]
  have d02 : dist p0 p2 = 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [p0, p2]
  have e1 := hα p0 hp0 p1 hp1 h01
  have e2 := hα p0 hp0 p2 hp2 h02
  linarith

end Benchmarks

end Papers.arxiv_2105_07689

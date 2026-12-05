module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel McGinnis and Shira Zerbib, "Line transversals in families of connected sets in the plane",
arXiv:2103.05565 (2021-03-09), https://arxiv.org/abs/2103.05565. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Geometry.Convex.HyperplaneTransversal
public import PaperLib.Geometry.Convex.Transversal.LinePiercing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice

/-!
# Core Definitions and Section 1 Lemmas for Planar Line Transversals

Core definitions and foundational Section 1 geometric lemmas for McGinnis and Zerbib,
*Line transversals in families of connected sets in the plane* (`arXiv:2103.05565`, 2021-03-09),
formalized in Lean 4 over `EuclideanSpace ℝ (Fin 2)` and `AffineSubspace ℝ E` by re-exporting
and bridging the canonical `PaperLib` infrastructure from
`PaperLib.Geometry.Convex.HyperplaneTransversal` and
`PaperLib.Geometry.Convex.Transversal.LinePiercing`.

## Main declarations

- **Affine lines**: `Papers.arxiv_2103_05565.IsAffineLine` (re-exporting `Convex.IsAffineLine`),
  `Papers.arxiv_2103_05565.isAffineLine_def`, `Papers.arxiv_2103_05565.isAffineLine_iff`,
  `Papers.arxiv_2103_05565.IsAffineLine.nonempty`,
  `Papers.arxiv_2103_05565.isAffineLine_affineSpan_pair`,
  `Papers.arxiv_2103_05565.isAffineLine_map_iff`,
  `Papers.arxiv_2103_05565.IsAffineLine.exists_inner_eq`,
  `Papers.arxiv_2103_05565.isAffineLine_setOf_inner_eq`,
  `Papers.arxiv_2103_05565.IsAffineLine.exists_point_dir`.
- **Transversals, property $T(r)$, line piercing, line-piercing number, and tight triples**:
  `Papers.arxiv_2103_05565.HasLineTransversal` (re-exporting
  `AffineSubspace.HasTransversal ℝ 1`, bridged to `Convex.HasLineTransversal` via
  `Papers.arxiv_2103_05565.hasLineTransversal_iff_convex`),
  `Papers.arxiv_2103_05565.HasPropertyT` (`Convex.HasPropertyT`),
  `Papers.arxiv_2103_05565.IsPiercedByLines` (`Convex.IsPiercedByLines`),
  `Papers.arxiv_2103_05565.IsPiercedByLinesThrough` (`Convex.IsPiercedByLinesThrough`),
  `Papers.arxiv_2103_05565.linePiercingNumber` (`Convex.linePiercingNumber`),
  `Papers.arxiv_2103_05565.IsTightTriple` (`Convex.IsTightTriple`),
  `Papers.arxiv_2103_05565.IsTightTripleLiteral`, together with `_def` and `_iff` unfolding
  lemmas, affine invariance (`Papers.arxiv_2103_05565.*_image_iff`),
  `Papers.arxiv_2103_05565.isPiercedByLines_mono`,
  `Papers.arxiv_2103_05565.linePiercingNumber_le_iff`, and
  `Papers.arxiv_2103_05565.isTightTriple_of_isTightTripleLiteral`.
- **Section 1 lemmas**:
  `Papers.arxiv_2103_05565.nonempty_inter_of_nonempty_inter_convexHull`,
  `Papers.arxiv_2103_05565.isTightTriple_of_hasLineTransversal`,
  `Papers.arxiv_2103_05565.isTightTriple_convexHull_iff`,
  `Papers.arxiv_2103_05565.isTightTriple_of_eq_left`,
  `Papers.arxiv_2103_05565.isTightTriple_of_eq_mid`,
  `Papers.arxiv_2103_05565.isTightTriple_of_eq_right`.
- **Literal-definition counterexample**:
  `Papers.arxiv_2103_05565.exists_compact_connected_hasLineTransversal_not_isTightTripleLiteral`.

## Source correspondence

- `main.tex` (`arXiv:2103.05565`, 2021-03-09):
  - Abstract and Section 1 (Introduction): definitions of line transversal, property $T(r)$,
    piercing by $k$ lines, line-piercing number, and tight triple.
  - Section 1, p. 2: `nonempty_inter_of_nonempty_inter_convexHull`,
    `isTightTriple_of_hasLineTransversal`, `isTightTriple_convexHull_iff`.
  - Section 3 (Concluding remarks): `IsPiercedByLinesThrough` (piercing by $k$ lines with a fixed
    point $q$ lying on one of the lines).

## Formalization notes

- See `Papers/arxiv_2103_05565/README.md` (`## Formalization Notes`) for the typographical
  discrepancy in the compiled source text (`arXiv:2103.05565`, Abstract and Section 1), which
  writes $\mathrm{conv}(A \cup B) \cap \mathrm{conv}(A \cup C) \cap \mathrm{conv}(B \cap C) \neq
  \emptyset$ (`Papers.arxiv_2103_05565.IsTightTripleLiteral`) with $B \cap C$ instead of
  $B \cup C$ in the third factor. As noted immediately afterwards in Section 1, any triple admitting
  a line transversal is tight and tightness is preserved under convex hulls; these properties hold
  for the intended symmetric definition `Papers.arxiv_2103_05565.IsTightTriple`
  ($\mathrm{conv}(A \cup B) \cap \mathrm{conv}(A \cup C) \cap \mathrm{conv}(B \cup C) \neq
  \emptyset$), whereas `Papers.arxiv_2103_05565.IsTightTripleLiteral` fails even for three
  disjoint collinear singletons; see
  `Papers.arxiv_2103_05565.exists_compact_connected_hasLineTransversal_not_isTightTripleLiteral`.
- General affine-line, $1$-transversal, property $T(r)$, line-piercing, and tight-triple theory
  is shared from `PaperLib.Geometry.Convex.HyperplaneTransversal` and
  `PaperLib.Geometry.Convex.Transversal.LinePiercing` and re-exported here.
-/

public section

namespace Papers.arxiv_2103_05565

open Set

/-! ### Affine lines -/

section AffineLine

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- An affine subspace over `ℝ` is an affine line if it is nonempty and its direction has `ℝ`-rank
`1` (re-exported from `Convex.IsAffineLine`). -/
abbrev IsAffineLine (L : AffineSubspace ℝ P) : Prop :=
  Convex.IsAffineLine L

/-- Characterization of `Papers.arxiv_2103_05565.IsAffineLine` as `Module.finrank ℝ L.direction =
1`. -/
theorem isAffineLine_def (L : AffineSubspace ℝ P) :
    IsAffineLine L = (Module.finrank ℝ L.direction = 1) :=
  propext Convex.isAffineLine_iff_finrank

/-- Characterization of `Papers.arxiv_2103_05565.IsAffineLine`. -/
theorem isAffineLine_iff (L : AffineSubspace ℝ P) :
    IsAffineLine L ↔ Module.finrank ℝ L.direction = 1 :=
  Convex.isAffineLine_iff_finrank

/-- Every affine line is nonempty as a set of points. -/
theorem IsAffineLine.nonempty {L : AffineSubspace ℝ P} (hL : IsAffineLine L) :
    (L : Set P).Nonempty :=
  Convex.IsAffineLine.nonempty hL

/-- The affine span of two distinct points is an affine line. -/
theorem isAffineLine_affineSpan_pair {p q : P} (hpq : p ≠ q) :
    IsAffineLine (affineSpan ℝ ({p, q} : Set P)) :=
  Convex.isAffineLine_affineSpan_pair hpq

/-- Every affine line has a parametric representation `Set.range (fun t : ℝ ↦ (t • v) +ᵥ p)` with
nonzero direction vector `v`. -/
theorem IsAffineLine.exists_point_dir {L : AffineSubspace ℝ P} (hL : IsAffineLine L) :
    ∃ p : P, ∃ v : V, v ≠ 0 ∧ (L : Set P) = Set.range (fun t : ℝ ↦ (t • v) +ᵥ p) :=
  Convex.IsAffineLine.exists_point_dir hL

end AffineLine

/-- An affine equivalence maps an affine subspace to an affine line if and only if the original
subspace is an affine line. -/
theorem isAffineLine_map_iff {V₁ P₁ V₂ P₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ P₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ P₂]
    (e : P₁ ≃ᵃ[ℝ] P₂) (L : AffineSubspace ℝ P₁) :
    IsAffineLine (L.map (e : P₁ →ᵃ[ℝ] P₂)) ↔ IsAffineLine L :=
  Convex.isAffineLine_map_iff e L

section PlanarLines

/-- Every affine line in `EuclideanSpace ℝ (Fin 2)` is the level set `{z | inner ℝ u z = c}` of a
nonzero normal vector `u`. -/
theorem IsAffineLine.exists_inner_eq {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : IsAffineLine L) :
    ∃ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧
      ∃ c : ℝ, (L : Set (EuclideanSpace ℝ (Fin 2))) = {z | inner ℝ u z = c} :=
  Convex.IsAffineLine.exists_inner_eq hL

/-- Every nonzero vector `u` and scalar `c` define an affine line `{z | inner ℝ u z = c}` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isAffineLine_setOf_inner_eq {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (c : ℝ) :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      IsAffineLine L ∧ (L : Set (EuclideanSpace ℝ (Fin 2))) = {z | inner ℝ u z = c} :=
  Convex.isAffineLine_setOf_inner_eq hu c

end PlanarLines

/-! ### Transversals, property $T(r)$, line piercing, and tight triples -/

section FamilyPredicates

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A family of sets `G` has a line transversal if it admits an affine `1`-transversal
(re-exported from `AffineSubspace.HasTransversal ℝ 1`). -/
abbrev HasLineTransversal (G : Set (Set E)) : Prop :=
  AffineSubspace.HasTransversal ℝ 1 G

/-- Definitional unfolding of `Papers.arxiv_2103_05565.HasLineTransversal`. -/
theorem hasLineTransversal_def (G : Set (Set E)) :
    HasLineTransversal G = AffineSubspace.HasTransversal ℝ 1 G :=
  rfl

/-- Bridge between `Papers.arxiv_2103_05565.HasLineTransversal` and
`Convex.HasLineTransversal`. -/
theorem hasLineTransversal_iff_convex (G : Set (Set E)) :
    HasLineTransversal G ↔ Convex.HasLineTransversal (Subtype.val : ↥G → Set E) :=
  AffineSubspace.hasTransversal_one_iff_hasLineTransversal

/-- Characterization of `Papers.arxiv_2103_05565.HasLineTransversal`. -/
theorem hasLineTransversal_iff (G : Set (Set E)) :
    HasLineTransversal G ↔
      ∃ L : AffineSubspace ℝ E, IsAffineLine L ∧ ∀ S ∈ G, (S ∩ (L : Set E)).Nonempty := by
  rw [hasLineTransversal_def, AffineSubspace.hasTransversal_iff]
  exact exists_congr fun L ↦ Convex.isTransversal_one_iff_isAffineLine

/-- A family `F` has property $T(r)$ if every subfamily of size at most `r` admits a line
transversal (re-exported from `Convex.HasPropertyT`). -/
abbrev HasPropertyT (r : ℕ) (F : Set (Set E)) : Prop :=
  Convex.HasPropertyT r F

/-- Definitional unfolding of `Papers.arxiv_2103_05565.HasPropertyT`. -/
theorem hasPropertyT_def (r : ℕ) (F : Set (Set E)) :
    HasPropertyT r F =
      (∀ G : Finset (Set E),
        (G : Set (Set E)) ⊆ F → G.card ≤ r → HasLineTransversal (G : Set (Set E))) :=
  propext Convex.hasPropertyT_iff

/-- Characterization of `Papers.arxiv_2103_05565.HasPropertyT`. -/
theorem hasPropertyT_iff (r : ℕ) (F : Set (Set E)) :
    HasPropertyT r F ↔
      ∀ G : Finset (Set E),
        (G : Set (Set E)) ⊆ F → G.card ≤ r → HasLineTransversal (G : Set (Set E)) :=
  Convex.hasPropertyT_iff

/-- A family `F` is pierced by `k` lines if there exist `k` affine lines whose union intersects
every member of `F` (re-exported from `Convex.IsPiercedByLines`). -/
abbrev IsPiercedByLines (k : ℕ) (F : Set (Set E)) : Prop :=
  Convex.IsPiercedByLines k F

/-- Definitional unfolding of `Papers.arxiv_2103_05565.IsPiercedByLines`. -/
theorem isPiercedByLines_def (k : ℕ) (F : Set (Set E)) :
    IsPiercedByLines k F =
      (∃ L : Fin k → AffineSubspace ℝ E,
        (∀ i, IsAffineLine (L i)) ∧ ∀ S ∈ F, ∃ i, (S ∩ (L i : Set E)).Nonempty) :=
  propext Convex.isPiercedByLines_iff

/-- Characterization of `Papers.arxiv_2103_05565.IsPiercedByLines`. -/
theorem isPiercedByLines_iff (k : ℕ) (F : Set (Set E)) :
    IsPiercedByLines k F ↔
      ∃ L : Fin k → AffineSubspace ℝ E,
        (∀ i, IsAffineLine (L i)) ∧ ∀ S ∈ F, ∃ i, (S ∩ (L i : Set E)).Nonempty :=
  Convex.isPiercedByLines_iff

/-- A family `F` is pierced by `k` lines with one line passing through `q` if there exist `k`
affine lines, at least one containing `q`, whose union intersects every member of `F`
(re-exported from `Convex.IsPiercedByLinesThrough`). -/
abbrev IsPiercedByLinesThrough (k : ℕ) (q : E) (F : Set (Set E)) : Prop :=
  Convex.IsPiercedByLinesThrough k q F

/-- Definitional unfolding of `Papers.arxiv_2103_05565.IsPiercedByLinesThrough`. -/
theorem isPiercedByLinesThrough_def (k : ℕ) (q : E) (F : Set (Set E)) :
    IsPiercedByLinesThrough k q F =
      (∃ L : Fin k → AffineSubspace ℝ E,
        (∀ i, IsAffineLine (L i)) ∧ (∃ i, q ∈ L i) ∧
          ∀ S ∈ F, ∃ i, (S ∩ (L i : Set E)).Nonempty) :=
  propext Convex.isPiercedByLinesThrough_iff

/-- Characterization of `Papers.arxiv_2103_05565.IsPiercedByLinesThrough`. -/
theorem isPiercedByLinesThrough_iff (k : ℕ) (q : E) (F : Set (Set E)) :
    IsPiercedByLinesThrough k q F ↔
      ∃ L : Fin k → AffineSubspace ℝ E,
        (∀ i, IsAffineLine (L i)) ∧ (∃ i, q ∈ L i) ∧ ∀ S ∈ F, ∃ i, (S ∩ (L i : Set E)).Nonempty :=
  Convex.isPiercedByLinesThrough_iff

/-- Three sets `A, B, C` form a tight triple if
`convexHull ℝ (A ∪ B) ∩ convexHull ℝ (A ∪ C) ∩ convexHull ℝ (B ∪ C)` is nonempty
(re-exported from `Convex.IsTightTriple`). -/
abbrev IsTightTriple (A B C : Set E) : Prop :=
  Convex.IsTightTriple A B C

/-- Definitional unfolding of `Papers.arxiv_2103_05565.IsTightTriple`. -/
theorem isTightTriple_def (A B C : Set E) :
    IsTightTriple A B C =
      (convexHull ℝ (A ∪ B) ∩ convexHull ℝ (A ∪ C) ∩ convexHull ℝ (B ∪ C)).Nonempty :=
  propext Convex.isTightTriple_iff

/-- Characterization of `Papers.arxiv_2103_05565.IsTightTriple`. -/
theorem isTightTriple_iff (A B C : Set E) :
    IsTightTriple A B C ↔
      (convexHull ℝ (A ∪ B) ∩ convexHull ℝ (A ∪ C) ∩ convexHull ℝ (B ∪ C)).Nonempty :=
  Convex.isTightTriple_iff

/-- Literal reading of the compiled source text for tight triples, with `B ∩ C` in place of
`B ∪ C` in the third factor. -/
def IsTightTripleLiteral (A B C : Set E) : Prop :=
  (convexHull ℝ (A ∪ B) ∩ convexHull ℝ (A ∪ C) ∩ convexHull ℝ (B ∩ C)).Nonempty

/-- Definitional unfolding of `Papers.arxiv_2103_05565.IsTightTripleLiteral`. -/
theorem isTightTripleLiteral_def (A B C : Set E) :
    IsTightTripleLiteral A B C =
      (convexHull ℝ (A ∪ B) ∩ convexHull ℝ (A ∪ C) ∩ convexHull ℝ (B ∩ C)).Nonempty := by
  rfl

/-- Characterization of `Papers.arxiv_2103_05565.IsTightTripleLiteral`. -/
@[simp, grind =]
theorem isTightTripleLiteral_iff (A B C : Set E) :
    IsTightTripleLiteral A B C ↔
      (convexHull ℝ (A ∪ B) ∩ convexHull ℝ (A ∪ C) ∩ convexHull ℝ (B ∩ C)).Nonempty :=
  Iff.rfl

/-- The literal source tight-triple condition implies `Papers.arxiv_2103_05565.IsTightTriple`. -/
theorem isTightTriple_of_isTightTripleLiteral {A B C : Set E}
    (h : IsTightTripleLiteral A B C) : IsTightTriple A B C := by
  rw [isTightTripleLiteral_iff] at h
  rw [isTightTriple_iff]
  exact h.mono (Set.inter_subset_inter_right _
    (convexHull_mono (Set.inter_subset_left.trans Set.subset_union_left)))

/-- Piercing by `k₁` lines implies piercing by `k₂` lines whenever `k₁ ≤ k₂` and `0 < k₁`. -/
theorem isPiercedByLines_mono_of_pos {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₁ : 0 < k₁)
    {F : Set (Set E)} (hF : IsPiercedByLines k₁ F) : IsPiercedByLines k₂ F :=
  Convex.isPiercedByLines_mono_of_pos hk hk₁ hF

/-- Piercing by `k₁` lines implies piercing by `k₂` lines whenever `k₁ ≤ k₂` in a nontrivial
real vector space. -/
theorem isPiercedByLines_mono [Nontrivial E] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {F : Set (Set E)} (hF : IsPiercedByLines k₁ F) : IsPiercedByLines k₂ F :=
  Convex.isPiercedByLines_mono hk hF

/-- A subfamily of a `k`-pierceable family is also `k`-pierceable. -/
theorem isPiercedByLines_subset {k : ℕ} {F₁ F₂ : Set (Set E)}
    (hF : IsPiercedByLines k F₂) (hsub : F₁ ⊆ F₂) : IsPiercedByLines k F₁ :=
  Convex.isPiercedByLines_subset hF hsub

/-- Piercing with a pinned point implies unpinned piercing by the same number of lines. -/
theorem isPiercedByLines_of_isPiercedByLinesThrough {k : ℕ} {q : E} {F : Set (Set E)}
    (hF : IsPiercedByLinesThrough k q F) : IsPiercedByLines k F :=
  Convex.isPiercedByLines_of_isPiercedByLinesThrough hF

/-- The line-piercing number of a family `F` is the infimum in `ℕ∞` of the numbers `k : ℕ` such
that `F` is pierced by `k` affine lines (re-exported from `Convex.linePiercingNumber`). -/
noncomputable abbrev linePiercingNumber (F : Set (Set E)) : ℕ∞ :=
  Convex.linePiercingNumber F

/-- Definitional unfolding of `Papers.arxiv_2103_05565.linePiercingNumber`. -/
theorem linePiercingNumber_def (F : Set (Set E)) :
    linePiercingNumber F = ⨅ (k : ℕ) (_ : IsPiercedByLines k F), (k : ℕ∞) :=
  Convex.linePiercingNumber_def F

/-- If `F` is pierced by `k` lines, then its line-piercing number is at most `k`. -/
theorem linePiercingNumber_le_of_isPiercedByLines {k : ℕ} {F : Set (Set E)}
    (hF : IsPiercedByLines k F) : linePiercingNumber F ≤ k :=
  Convex.linePiercingNumber_le_of_isPiercedByLines hF

/-- In a nontrivial real vector space, a family has line-piercing number at most `k` if and only if
it is pierced by `k` lines. -/
theorem linePiercingNumber_le_iff [Nontrivial E] {k : ℕ} {F : Set (Set E)} :
    linePiercingNumber F ≤ k ↔ IsPiercedByLines k F :=
  Convex.linePiercingNumber_le_iff

end FamilyPredicates

/-! ### Affine invariance -/

section AffineInvariance

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]

private lemma image_inter_affineLine_map_nonempty (e : E₁ ≃ᵃ[ℝ] E₂) (S : Set E₁)
    (L : AffineSubspace ℝ E₁) :
    ((e '' S) ∩ (L.map (e : E₁ →ᵃ[ℝ] E₂) : Set E₂)).Nonempty ↔ (S ∩ (L : Set E₁)).Nonempty := by
  rw [AffineSubspace.coe_map, AffineEquiv.coe_coe, ← Set.image_inter e.injective,
    Set.image_nonempty]

private lemma symm_image_image (e : E₁ ≃ᵃ[ℝ] E₂) (S : Set E₁) :
    (e.symm : E₂ → E₁) '' ((e : E₁ → E₂) '' S) = S := by
  ext x
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ by rw [← hy, e.symm_apply_apply]; exact hz,
    fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩

private lemma image_symm_image_family (e : E₁ ≃ᵃ[ℝ] E₂) (F : Set (Set E₁)) :
    (fun T : Set E₂ ↦ (e.symm : E₂ → E₁) '' T) ''
      ((fun S : Set E₁ ↦ (e : E₁ → E₂) '' S) '' F) = F := by
  ext S
  simp only [Set.mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨S₀, hS₀, hS⟩ ↦ by rwa [← hS, symm_image_image],
    fun hS ↦ ⟨S, hS, symm_image_image e S⟩⟩

private lemma hasLineTransversal_image (e : E₁ ≃ᵃ[ℝ] E₂) {G : Set (Set E₁)}
    (hG : HasLineTransversal G) :
    HasLineTransversal ((fun S : Set E₁ ↦ (e : E₁ → E₂) '' S) '' G) := by
  rw [hasLineTransversal_iff] at hG ⊢
  obtain ⟨L, hL, hcov⟩ := hG
  refine ⟨L.map (e : E₁ →ᵃ[ℝ] E₂), (isAffineLine_map_iff e L).mpr hL, ?_⟩
  rintro T ⟨S, hS, rfl⟩
  exact (image_inter_affineLine_map_nonempty e S L).mpr (hcov S hS)

/-- Existence of a line transversal is invariant under affine equivalences. -/
theorem hasLineTransversal_image_iff (e : E₁ ≃ᵃ[ℝ] E₂) (G : Set (Set E₁)) :
    HasLineTransversal ((fun S : Set E₁ ↦ (e : E₁ → E₂) '' S) '' G) ↔ HasLineTransversal G := by
  refine ⟨fun h ↦ ?_, hasLineTransversal_image e⟩
  rw [← image_symm_image_family e G]
  exact hasLineTransversal_image e.symm h

/-- Property $T(r)$ is invariant under affine equivalences. -/
theorem hasPropertyT_image_iff (e : E₁ ≃ᵃ[ℝ] E₂) (r : ℕ) (F : Set (Set E₁)) :
    HasPropertyT r ((fun S : Set E₁ ↦ (e : E₁ → E₂) '' S) '' F) ↔ HasPropertyT r F :=
  Convex.hasPropertyT_image_iff e r F

/-- Being pierced by `k` lines is invariant under affine equivalences. -/
theorem isPiercedByLines_image_iff (e : E₁ ≃ᵃ[ℝ] E₂) (k : ℕ)
    (F : Set (Set E₁)) :
    IsPiercedByLines k ((fun S : Set E₁ ↦ (e : E₁ → E₂) '' S) '' F) ↔ IsPiercedByLines k F :=
  Convex.isPiercedByLines_image_iff e k F

/-- Being pierced by `k` lines with one line passing through a given point is invariant under affine
equivalences. -/
theorem isPiercedByLinesThrough_image_iff (e : E₁ ≃ᵃ[ℝ] E₂) (k : ℕ) (q : E₁)
    (F : Set (Set E₁)) :
    IsPiercedByLinesThrough k (e q) ((fun S : Set E₁ ↦ (e : E₁ → E₂) '' S) '' F) ↔
      IsPiercedByLinesThrough k q F :=
  Convex.isPiercedByLinesThrough_image_iff e k q F

/-- Forming a tight triple is invariant under affine equivalences. -/
theorem isTightTriple_image_iff (e : E₁ ≃ᵃ[ℝ] E₂) (A B C : Set E₁) :
    IsTightTriple ((e : E₁ → E₂) '' A) ((e : E₁ → E₂) '' B) ((e : E₁ → E₂) '' C) ↔
      IsTightTriple A B C :=
  Convex.isTightTriple_image_iff e A B C

end AffineInvariance

/-! ### Section 1 geometric lemmas -/

section SectionOne

/-- If `S` is a connected set in `ℝ²` and an affine line `L` intersects `convexHull ℝ S`, then
`L` intersects `S`. -/
theorem nonempty_inter_of_nonempty_inter_convexHull
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsConnected S)
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hL : IsAffineLine L)
    (h : (convexHull ℝ S ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    (S ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
  Convex.nonempty_inter_of_nonempty_inter_convexHull hS hL h

/-- If three sets `A, B, C` admit a line transversal, then they form a tight triple. -/
theorem isTightTriple_of_hasLineTransversal {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B C : Set E} (h : HasLineTransversal ({A, B, C} : Set (Set E))) :
    IsTightTriple A B C :=
  Convex.isTightTriple_of_hasTransversal h

/-- Three sets form a tight triple if and only if their convex hulls form a tight triple. -/
theorem isTightTriple_convexHull_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A B C : Set E) :
    IsTightTriple (convexHull ℝ A) (convexHull ℝ B) (convexHull ℝ C) ↔ IsTightTriple A B C :=
  Convex.isTightTriple_convexHull_iff A B C

/-- Any triple `(A, B, C)` with `A` nonempty and `A = B` is a tight triple. -/
theorem isTightTriple_of_eq_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B C : Set E} (hA : A.Nonempty) (h : A = B) : IsTightTriple A B C :=
  Convex.isTightTriple_of_eq_left hA h

/-- Any triple `(A, B, C)` with `A` nonempty and `A = C` is a tight triple. -/
theorem isTightTriple_of_eq_mid {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B C : Set E} (hA : A.Nonempty) (h : A = C) : IsTightTriple A B C :=
  Convex.isTightTriple_of_eq_mid hA h

/-- Any triple `(A, B, C)` with `B` nonempty and `B = C` is a tight triple. -/
theorem isTightTriple_of_eq_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B C : Set E} (hB : B.Nonempty) (h : B = C) : IsTightTriple A B C :=
  Convex.isTightTriple_of_eq_right hB h

/-- Counterexample on three compact, connected collinear planar singletons showing that admitting a
line transversal does not imply `Papers.arxiv_2103_05565.IsTightTripleLiteral` (the literal
$\mathrm{conv}(B \cap C)$ wording of the source text). -/
theorem exists_compact_connected_hasLineTransversal_not_isTightTripleLiteral :
    ∃ A B C : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact A ∧ IsConnected A ∧
      IsCompact B ∧ IsConnected B ∧
      IsCompact C ∧ IsConnected C ∧
      HasLineTransversal ({A, B, C} : Set (Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ¬ IsTightTripleLiteral A B C := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(-1 : ℝ), 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(0 : ℝ), 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(1 : ℝ), 0]
  have h12 : p₁ ≠ p₂ := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [p₁, p₂] at h0
  have h01 : p₀ ≠ p₁ := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [p₀, p₁] at h0
  let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := affineSpan ℝ ({p₀, p₁} : Set _)
  have hL : IsAffineLine L := isAffineLine_affineSpan_pair h01
  have hp₀L : p₀ ∈ L := left_mem_affineSpan_pair ℝ p₀ p₁
  have hp₁L : p₁ ∈ L := right_mem_affineSpan_pair ℝ p₀ p₁
  have hp₂_eq : (-1 : ℝ) • (p₀ -ᵥ p₁) +ᵥ p₁ = p₂ := by
    ext i
    fin_cases i <;> simp [p₀, p₁, p₂]
  have hp₂L : p₂ ∈ L := hp₂_eq ▸ L.smul_vsub_vadd_mem (-1) hp₀L hp₁L hp₁L
  refine ⟨{p₀}, {p₁}, {p₂}, isCompact_singleton, isConnected_singleton,
    isCompact_singleton, isConnected_singleton, isCompact_singleton, isConnected_singleton,
    ?_, ?_⟩
  · rw [hasLineTransversal_iff]
    refine ⟨L, hL, ?_⟩
    rintro S (rfl | rfl | rfl)
    · exact ⟨p₀, Set.mem_singleton p₀, hp₀L⟩
    · exact ⟨p₁, Set.mem_singleton p₁, hp₁L⟩
    · exact ⟨p₂, Set.mem_singleton p₂, hp₂L⟩
  · rw [isTightTripleLiteral_iff, Set.singleton_inter_eq_empty.mpr h12, convexHull_empty,
      Set.inter_empty]
    exact Set.not_nonempty_empty

end SectionOne

end Papers.arxiv_2103_05565

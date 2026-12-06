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

public import Papers.arxiv_2105_07689.PolygonalTorus

/-!
# Almost Regular Simplices and Regular Polygonal Tori

Formalization of the embedding of regular simplices into `(m, r)`-regular polygonal tori,
realizations of distance matrices (`Papers.arxiv_2105_07689.MatrixRealizedBy`,
`Papers.arxiv_2105_07689.MatrixRealizedFrom`), almost regular matrices
(`Papers.arxiv_2105_07689.matrixMaxEntry`,
`Papers.arxiv_2105_07689.IsAlmostRegularMatrix`), the Frankl--Pach--Reiher--Rödl
decomposition of almost regular matrices into products of regular simplices, and the embedding of
almost regular simplices (`Papers.arxiv_2105_07689.IsAlmostRegularSimplex`) into `m`-regular
polygonal tori.

## Main declarations

* `Papers.arxiv_2105_07689.regularSimplex_embedsInto_modelMRRegularTorus`,
  `Papers.arxiv_2105_07689.IsRegularSimplexSet.embedsInto_modelMRRegularTorus`,
  `Papers.arxiv_2105_07689.IsRegularSimplexSet.embedsInto_mrRegularPolygonalTorus`,
  `Papers.arxiv_2105_07689.equilateralSimplex_embedsInto_mrRegularPolygonalTorus`: isometric
  embeddings of regular simplices and equilateral `Affine.Simplex` vertex sets into
  `(m, r)`-regular polygonal tori for every `m ≥ 2`.
* `Papers.arxiv_2105_07689.MatrixRealizedBy`,
  `Papers.arxiv_2105_07689.matrixRealizedBy_def`,
  `Papers.arxiv_2105_07689.matrixRealizedBy_iff`,
  `Papers.arxiv_2105_07689.matrixRealizedBy_iff_norm`,
  `Papers.arxiv_2105_07689.MatrixRealizedBy.apply`,
  `Papers.arxiv_2105_07689.MatrixRealizedBy.diag`,
  `Papers.arxiv_2105_07689.MatrixRealizedBy.isSymm`,
  `Papers.arxiv_2105_07689.MatrixRealizedBy.nonneg`,
  `Papers.arxiv_2105_07689.MatrixRealizedBy.injective_of_pos`,
  `Papers.arxiv_2105_07689.MatrixRealizedFrom`,
  `Papers.arxiv_2105_07689.matrixRealizedFrom_def`,
  `Papers.arxiv_2105_07689.matrixRealizedFrom_iff`,
  `Papers.arxiv_2105_07689.MatrixRealizedFrom.finite`,
  `Papers.arxiv_2105_07689.MatrixRealizedFrom.nonempty`,
  `Papers.arxiv_2105_07689.MatrixRealizedFrom.embedsInto`.
* `Papers.arxiv_2105_07689.matrixMaxEntry`,
  `Papers.arxiv_2105_07689.matrixMaxEntry_def`,
  `Papers.arxiv_2105_07689.matrixMaxEntry_eq_zero_of_zero`,
  `Papers.arxiv_2105_07689.le_matrixMaxEntry`,
  `Papers.arxiv_2105_07689.exists_eq_matrixMaxEntry`,
  `Papers.arxiv_2105_07689.matrixMaxEntry_nonneg_of_diag_zero`,
  `Papers.arxiv_2105_07689.matrixMaxEntry_le_iff`,
  `Papers.arxiv_2105_07689.matrixMaxEntry_eq_iff`.
* `Papers.arxiv_2105_07689.IsAlmostRegularMatrix`,
  `Papers.arxiv_2105_07689.isAlmostRegularMatrix_def`,
  `Papers.arxiv_2105_07689.isAlmostRegularMatrix_iff`,
  `Papers.arxiv_2105_07689.IsAlmostRegularMatrix.isSymm`,
  `Papers.arxiv_2105_07689.IsAlmostRegularMatrix.diag_eq_zero`,
  `Papers.arxiv_2105_07689.IsAlmostRegularMatrix.off_diag_pos`,
  `Papers.arxiv_2105_07689.IsAlmostRegularMatrix.sum_sq_diff_lt`,
  `Papers.arxiv_2105_07689.IsAlmostRegularMatrix.entry_nonneg`,
  `Papers.arxiv_2105_07689.IsAlmostRegularMatrix.sq_le_matrixMaxEntry_sq`,
  `Papers.arxiv_2105_07689.IsAlmostRegularMatrix.matrixMaxEntry_pos`,
  `Papers.arxiv_2105_07689.IsAlmostRegularMatrix.two_le`,
  `Papers.arxiv_2105_07689.IsAlmostRegularMatrix.exists_pair_lt_eq_matrixMaxEntry`,
  `Papers.arxiv_2105_07689.IsAlmostRegularMatrix.exists_realizedFrom_prod_regularSimplices`.
* `Papers.arxiv_2105_07689.IsAlmostRegularSimplex`,
  `Papers.arxiv_2105_07689.isAlmostRegularSimplex_def`,
  `Papers.arxiv_2105_07689.isAlmostRegularSimplex_iff`,
  `Papers.arxiv_2105_07689.IsAlmostRegularSimplex.finite`,
  `Papers.arxiv_2105_07689.IsAlmostRegularSimplex.nonempty`,
  `Papers.arxiv_2105_07689.IsAlmostRegularSimplex.isSimplexSet`,
  `Papers.arxiv_2105_07689.IsAlmostRegularSimplex.embedsInto_mRegularPolygonalTorus`.
* Benchmarks:
  `Papers.arxiv_2105_07689.benchmarkAlmostRegularMatrix`,
  `Papers.arxiv_2105_07689.isAlmostRegularMatrix_benchmarkAlmostRegularMatrix`,
  `Papers.arxiv_2105_07689.benchmarkNonAlmostRegularMatrix`,
  `Papers.arxiv_2105_07689.not_isAlmostRegularMatrix_benchmarkNonAlmostRegularMatrix`,
  `Papers.arxiv_2105_07689.benchmarkAlmostRegularTriangle`,
  `Papers.arxiv_2105_07689.isAlmostRegularSimplex_benchmarkAlmostRegularTriangle`,
  `Papers.arxiv_2105_07689.isSimplexSet_benchmarkAlmostRegularTriangle`,
  `Papers.arxiv_2105_07689.benchmarkAlmostRegularTriangle_embedsInto_threeRegularTorus`.

## Source correspondence

* `arXiv:2105.07689`
  `Simplices_and_Regular_Polygonal_Tori_in_Euclidean_Ramsey_Theory_ArXiv_v3.tex`
  (lines 112–170, Section 3.1):
  - Lemma 3.1 (lines 116–118):
    `Papers.arxiv_2105_07689.regularSimplex_embedsInto_modelMRRegularTorus`,
    `Papers.arxiv_2105_07689.IsRegularSimplexSet.embedsInto_mrRegularPolygonalTorus`,
    `Papers.arxiv_2105_07689.equilateralSimplex_embedsInto_mrRegularPolygonalTorus`.
  - Line 130 ("realized from"):
    `Papers.arxiv_2105_07689.MatrixRealizedBy`,
    `Papers.arxiv_2105_07689.MatrixRealizedFrom`.
  - Lemma 3.2 (lines 134–140):
    `Papers.arxiv_2105_07689.matrixMaxEntry`,
    `Papers.arxiv_2105_07689.IsAlmostRegularMatrix`,
    `Papers.arxiv_2105_07689.IsAlmostRegularMatrix.exists_realizedFrom_prod_regularSimplices`.
  - Line 160 ("almost regular", "almost regular simplex"):
    `Papers.arxiv_2105_07689.IsAlmostRegularMatrix`,
    `Papers.arxiv_2105_07689.IsAlmostRegularSimplex`.
  - Proposition 3.3 (lines 164–166):
    `Papers.arxiv_2105_07689.IsAlmostRegularSimplex.embedsInto_mRegularPolygonalTorus`.

## Formalization notes

None. (The `v2` proof typo in `b_{ij}` was corrected in `v3` at line 147.)
-/

public section

open scoped Real

namespace Papers.arxiv_2105_07689

/-! ### Section 1: Regular Simplices into `(m, r)`-Regular Polygonal Tori -/

section RegularIntoTorus

/-- Any regular simplex indexed by `Fin n` (`1 ≤ n`) embeds isometrically into the canonical
`(m, r)`-regular polygonal torus `Papers.arxiv_2105_07689.modelMRRegularTorus n m r` for every
`m ≥ 2` and some `r > 0`. -/
theorem regularSimplex_embedsInto_modelMRRegularTorus {E P : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace P] [NormedAddTorsor E P]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) {x : Fin n → P}
    (hx : IsRegularSimplexSet (Set.range x)) :
    ∃ r > 0, IsMRRegularPolygonalTorus m r (modelMRRegularTorus n m r) ∧
      EmbedsInto (Set.range x) (modelMRRegularTorus n m r) := by
  classical
  by_cases hsub : (Set.range x).Subsingleton
  · refine ⟨1, zero_lt_one, isMRRegularPolygonalTorus_modelMRRegularTorus hn hm zero_lt_one, ?_⟩
    exact embedsInto_modelMRRegularTorus_of_subsingleton hsub (by omega : 1 ≤ m) 1
  · have hnt : ∃ a b, a ∈ Set.range x ∧ b ∈ Set.range x ∧ a ≠ b := by
      by_contra h
      push Not at h
      exact hsub fun a ha b hb ↦ h a b ha hb
    have hcard : 2 ≤ (Set.range x).ncard :=
      (Set.one_lt_ncard_iff hx.isSimplexSet.finite).mpr hnt
    obtain ⟨α, hα_pos, hα⟩ := hx.exists_pos_dist_eq hcard
    have hsin_pos : 0 < Real.sin (Real.pi / m) := sin_pi_div_pos hm
    let r : ℝ := α / (2 * Real.sqrt 2 * Real.sin (Real.pi / m))
    have hr_pos : 0 < r := by positivity
    let p : EuclideanSpace ℝ (Fin 2) := Polygon.regular m 0 r 0 ⟨0, by omega⟩
    let p' : EuclideanSpace ℝ (Fin 2) := Polygon.regular m 0 r 0 ⟨1, by omega⟩
    have hp_mem : p ∈ modelRegularPolygon m r :=
      mem_modelRegularPolygon_iff.mpr ⟨⟨0, by omega⟩, rfl⟩
    have hp'_mem : p' ∈ modelRegularPolygon m r :=
      mem_modelRegularPolygon_iff.mpr ⟨⟨1, by omega⟩, rfl⟩
    have hpp' : dist p p' = α / Real.sqrt 2 := by
      change dist (Polygon.regular m 0 r 0 ⟨0, by omega⟩)
        (Polygon.regular m 0 r 0 ⟨1, by omega⟩) = α / Real.sqrt 2
      rw [dist_regular_zero_one hm 0 hr_pos.le 0]
      have hsin_ne : Real.sin (Real.pi / m) ≠ 0 := hsin_pos.ne'
      dsimp [r]
      field_simp [hsin_ne]
    let idx : Set.range x → Fin n := fun y ↦ Classical.choose y.2
    have hidx : ∀ y : Set.range x, x (idx y) = y.1 := fun y ↦ Classical.choose_spec y.2
    refine ⟨r, hr_pos, isMRRegularPolygonalTorus_modelMRRegularTorus hn hm hr_pos, ?_⟩
    rw [modelMRRegularTorus_def]
    refine embedsInto_planarProduct_of_dist_sq
      (fun j y ↦ if idx y = j then p else p')
      (fun j y ↦ by split_ifs <;> assumption)
      (fun y y' ↦ ?_)
    by_cases hyy' : y = y'
    · subst hyy'
      simp
    · have hii : idx y ≠ idx y' := fun h ↦ hyy' (Subtype.ext (by rw [← hidx y, ← hidx y', h]))
      have hne : (y : P) ≠ (y' : P) := fun h ↦ hyy' (Subtype.ext h)
      have hdist_y : dist (y : P) (y' : P) = α := hα y.1 y.2 y'.1 y'.2 hne
      rw [hdist_y]
      have hterm : ∀ j : Fin n,
          dist (if idx y = j then p else p') (if idx y' = j then p else p') ^ 2 =
            (if j = idx y then dist p p' ^ 2 else 0) +
              (if j = idx y' then dist p' p ^ 2 else 0) := by
        intro j
        by_cases h1 : idx y = j <;> by_cases h2 : idx y' = j
        · exact False.elim (hii (h1.trans h2.symm))
        · subst h1; simp [h2, Ne.symm h2]
        · subst h2; simp [h1, Ne.symm h1]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [dist_comm p' p, hpp', div_pow, Real.sq_sqrt (by norm_num)]
      ring

/-- Every regular simplex set `Δ` embeds isometrically into
`Papers.arxiv_2105_07689.modelMRRegularTorus (max 1 Δ.ncard) m r` for every `m ≥ 2` and some
`r > 0`. -/
theorem IsRegularSimplexSet.embedsInto_modelMRRegularTorus {E P : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace P] [NormedAddTorsor E P]
    {Δ : Set P} (hΔ : IsRegularSimplexSet Δ) {m : ℕ} (hm : 2 ≤ m) :
    ∃ r > 0, IsMRRegularPolygonalTorus m r (modelMRRegularTorus (max 1 Δ.ncard) m r) ∧
      EmbedsInto Δ (modelMRRegularTorus (max 1 Δ.ncard) m r) := by
  by_cases hne : Δ.Nonempty
  · have hpos : 0 < Δ.ncard := (Set.ncard_pos hΔ.isSimplexSet.finite).mpr hne
    have hmax : max 1 Δ.ncard = Δ.ncard := Nat.max_eq_right hpos
    rw [hmax]
    obtain ⟨e, _⟩ := hΔ.isSimplexSet.exists_fin_equiv
    let x : Fin Δ.ncard → P := fun i ↦ (e i : P)
    have hrange : Set.range x = Δ := by
      ext z
      simp only [Set.mem_range, x]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hz ↦ ⟨e.symm ⟨z, hz⟩, by simp⟩⟩
    obtain ⟨r, hr, hT, hE⟩ :=
      regularSimplex_embedsInto_modelMRRegularTorus hpos hm (hrange.symm ▸ hΔ)
    exact ⟨r, hr, hT, hE.mono hrange.symm.subset Set.Subset.rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    rw [Set.ncard_empty, Nat.max_eq_left zero_le_one]
    exact ⟨1, zero_lt_one,
      isMRRegularPolygonalTorus_modelMRRegularTorus le_rfl hm zero_lt_one, embedsInto_empty _⟩

/-- Every regular simplex set `Δ` embeds isometrically into an `(m, r)`-regular polygonal torus for
every `m ≥ 2` and some `r > 0`. -/
theorem IsRegularSimplexSet.embedsInto_mrRegularPolygonalTorus {E P : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace P] [NormedAddTorsor E P]
    {Δ : Set P} (hΔ : IsRegularSimplexSet Δ) {m : ℕ} (hm : 2 ≤ m) :
    ∃ (n : ℕ) (r : ℝ) (T : Set (EuclideanSpace ℝ (Fin (2 * n)))),
      1 ≤ n ∧ 0 < r ∧ IsMRRegularPolygonalTorus m r T ∧ EmbedsInto Δ T := by
  obtain ⟨r, hr, hT, hE⟩ := hΔ.embedsInto_modelMRRegularTorus hm
  exact ⟨max 1 Δ.ncard, r, modelMRRegularTorus (max 1 Δ.ncard) m r,
    le_max_left 1 Δ.ncard, hr, hT, hE⟩

/-- The vertex set of an equilateral `Affine.Simplex ℝ P d` embeds isometrically into
`Papers.arxiv_2105_07689.modelMRRegularTorus (d + 1) m r` for every `m ≥ 2` and some `r > 0`. -/
theorem equilateralSimplex_embedsInto_mrRegularPolygonalTorus {E P : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace P] [NormedAddTorsor E P]
    {d : ℕ} {s : Affine.Simplex ℝ P d} (hs : s.Equilateral) {m : ℕ} (hm : 2 ≤ m) :
    ∃ r > 0, EmbedsInto (Set.range s.points) (modelMRRegularTorus (d + 1) m r) := by
  obtain ⟨r, hr, _, hE⟩ := regularSimplex_embedsInto_modelMRRegularTorus
    (by omega : 1 ≤ d + 1) hm (isRegularSimplexSet_of_equilateral hs)
  exact ⟨r, hr, hE⟩

end RegularIntoTorus

/-! ### Section 2: Matrix Realizations, `matrixMaxEntry`, and Almost Regular Matrices -/

section Realization

variable {n : ℕ} {E : Type*} [PseudoMetricSpace E]

/-- A matrix `A : Matrix (Fin n) (Fin n) ℝ` is realized by an indexed family `z : Fin n → E` if
`dist (z i) (z j) = A i j` for all `i, j : Fin n`. -/
def MatrixRealizedBy (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → E) : Prop :=
  ∀ i j : Fin n, dist (z i) (z j) = A i j

/-- Definitional equality for `Papers.arxiv_2105_07689.MatrixRealizedBy`. -/
theorem matrixRealizedBy_def (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → E) :
    MatrixRealizedBy A z = (∀ i j : Fin n, dist (z i) (z j) = A i j) := by rfl

/-- Characterization of `Papers.arxiv_2105_07689.MatrixRealizedBy`. -/
@[grind =] theorem matrixRealizedBy_iff {A : Matrix (Fin n) (Fin n) ℝ} {z : Fin n → E} :
    MatrixRealizedBy A z ↔ ∀ i j : Fin n, dist (z i) (z j) = A i j := Iff.rfl

/-- Norm characterization of `Papers.arxiv_2105_07689.MatrixRealizedBy` in a seminormed
additive group. -/
theorem matrixRealizedBy_iff_norm {E' : Type*} [SeminormedAddCommGroup E']
    {A : Matrix (Fin n) (Fin n) ℝ} {z : Fin n → E'} :
    MatrixRealizedBy A z ↔ ∀ i j : Fin n, ‖z i - z j‖ = A i j := by
  simp only [matrixRealizedBy_iff, dist_eq_norm]

/-- Applying `Papers.arxiv_2105_07689.MatrixRealizedBy` at indices `i, j`. -/
theorem MatrixRealizedBy.apply {A : Matrix (Fin n) (Fin n) ℝ} {z : Fin n → E}
    (h : MatrixRealizedBy A z) (i j : Fin n) : dist (z i) (z j) = A i j :=
  h i j

/-- Any matrix realized by a family of points has zero diagonal. -/
theorem MatrixRealizedBy.diag {A : Matrix (Fin n) (Fin n) ℝ} {z : Fin n → E}
    (h : MatrixRealizedBy A z) (i : Fin n) : A i i = 0 := by
  rw [← h i i, dist_self]

/-- Any matrix realized by a family of points is symmetric. -/
theorem MatrixRealizedBy.isSymm {A : Matrix (Fin n) (Fin n) ℝ} {z : Fin n → E}
    (h : MatrixRealizedBy A z) : A.IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by rw [← h j i, ← h i j, dist_comm]

/-- Any matrix realized by a family of points has nonnegative entries. -/
theorem MatrixRealizedBy.nonneg {A : Matrix (Fin n) (Fin n) ℝ} {z : Fin n → E}
    (h : MatrixRealizedBy A z) (i j : Fin n) : 0 ≤ A i j := by
  rw [← h i j]
  exact dist_nonneg

/-- If `A` has strictly positive off-diagonal entries and
`Papers.arxiv_2105_07689.MatrixRealizedBy A z`, then `z` is injective. -/
theorem MatrixRealizedBy.injective_of_pos {A : Matrix (Fin n) (Fin n) ℝ} {z : Fin n → E}
    (h : MatrixRealizedBy A z) (hpos : ∀ i j : Fin n, i ≠ j → 0 < A i j) :
    Function.Injective z := by
  intro i j hij
  by_contra hne
  have h0 : dist (z i) (z j) = 0 := by rw [hij, dist_self]
  rw [h i j] at h0
  linarith [hpos i j hne]

/-- A matrix `A : Matrix (Fin n) (Fin n) ℝ` is realized from a subset `Z : Set E` if there exists
`z : Fin n → E` with `Set.range z = Z` and `Papers.arxiv_2105_07689.MatrixRealizedBy A z`. -/
def MatrixRealizedFrom (A : Matrix (Fin n) (Fin n) ℝ) (Z : Set E) : Prop :=
  ∃ z : Fin n → E, Set.range z = Z ∧ MatrixRealizedBy A z

/-- Definitional equality for `Papers.arxiv_2105_07689.MatrixRealizedFrom`. -/
theorem matrixRealizedFrom_def (A : Matrix (Fin n) (Fin n) ℝ) (Z : Set E) :
    MatrixRealizedFrom A Z = (∃ z : Fin n → E, Set.range z = Z ∧ MatrixRealizedBy A z) := by
  rfl

/-- Characterization of `Papers.arxiv_2105_07689.MatrixRealizedFrom`. -/
@[grind =] theorem matrixRealizedFrom_iff {A : Matrix (Fin n) (Fin n) ℝ} {Z : Set E} :
    MatrixRealizedFrom A Z ↔ ∃ z : Fin n → E, Set.range z = Z ∧ MatrixRealizedBy A z := Iff.rfl

/-- Any set realizing a finite matrix is finite. -/
theorem MatrixRealizedFrom.finite {A : Matrix (Fin n) (Fin n) ℝ} {Z : Set E}
    (h : MatrixRealizedFrom A Z) : Z.Finite := by
  rcases h with ⟨z, rfl, _⟩
  exact Set.finite_range z

/-- Any set realizing a matrix of size `n ≥ 1` is nonempty. -/
theorem MatrixRealizedFrom.nonempty {A : Matrix (Fin n) (Fin n) ℝ} {Z : Set E}
    (h : MatrixRealizedFrom A Z) (hn : 1 ≤ n) : Z.Nonempty := by
  rcases h with ⟨z, rfl, _⟩
  exact ⟨z ⟨0, hn⟩, Set.mem_range_self _⟩

/-- If `A` is realized from `Z` and from `Z'`, then `Z` embeds isometrically into `Z'`. -/
theorem MatrixRealizedFrom.embedsInto {F : Type*} [PseudoMetricSpace F]
    {A : Matrix (Fin n) (Fin n) ℝ} {Z : Set E} {Z' : Set F}
    (hZ : MatrixRealizedFrom A Z) (hZ' : MatrixRealizedFrom A Z') :
    EmbedsInto Z Z' := by
  classical
  rcases hZ with ⟨z, rfl, hz⟩
  rcases hZ' with ⟨z', rfl, hz'⟩
  refine (embedsInto_iff_exists_map (Set.range z) (Set.range z')).mpr ?_
  let idx : Set.range z → Fin n := fun x ↦ Classical.choose x.2
  have hidx : ∀ x : Set.range z, z (idx x) = x.1 := fun x ↦ Classical.choose_spec x.2
  refine ⟨fun x ↦ ⟨z' (idx x), Set.mem_range_self _⟩, fun x y ↦ ?_⟩
  rw [hz' (idx x) (idx y), ← hz (idx x) (idx y), hidx x, hidx y]

end Realization

section MaxEntry

/-- The supremum entry `α_max = max_{i, j} A i j` of `A : Matrix (Fin n) (Fin n) ℝ` (returning `0`
when `n = 0`). -/
noncomputable def matrixMaxEntry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (Set.range fun p : Fin n × Fin n ↦ A p.1 p.2)

/-- Definitional expansion of `Papers.arxiv_2105_07689.matrixMaxEntry`. -/
theorem matrixMaxEntry_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixMaxEntry A = sSup (Set.range fun p : Fin n × Fin n ↦ A p.1 p.2) := by rfl

/-- When `n = 0`, `Papers.arxiv_2105_07689.matrixMaxEntry A` evaluates to `0`. -/
@[simp] theorem matrixMaxEntry_eq_zero_of_zero (A : Matrix (Fin 0) (Fin 0) ℝ) :
    matrixMaxEntry A = 0 := by
  rw [matrixMaxEntry_def, Set.range_eq_empty, Real.sSup_empty]

/-- Every entry `A i j` is bounded above by `Papers.arxiv_2105_07689.matrixMaxEntry A`. -/
theorem le_matrixMaxEntry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    A i j ≤ matrixMaxEntry A := by
  rw [matrixMaxEntry_def]
  exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self (i, j))

/-- For `1 ≤ n`, `Papers.arxiv_2105_07689.matrixMaxEntry A` is attained at some pair of indices
`(i, j)`. -/
theorem exists_eq_matrixMaxEntry {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ i j : Fin n, A i j = matrixMaxEntry A := by
  let p₀ : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  obtain ⟨p, _, hp_max⟩ := Finset.exists_max_image Finset.univ
    (fun p : Fin n × Fin n ↦ A p.1 p.2) ⟨p₀, Finset.mem_univ p₀⟩
  refine ⟨p.1, p.2, le_antisymm (le_matrixMaxEntry A p.1 p.2) ?_⟩
  rw [matrixMaxEntry_def]
  refine csSup_le ⟨A p₀.1 p₀.2, p₀, rfl⟩ ?_
  rintro _ ⟨q, rfl⟩
  exact hp_max q (Finset.mem_univ q)

/-- If `A` has zero diagonal, then `0 ≤ Papers.arxiv_2105_07689.matrixMaxEntry A`. -/
theorem matrixMaxEntry_nonneg_of_diag_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i : Fin n, A i i = 0) : 0 ≤ matrixMaxEntry A := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [matrixMaxEntry_eq_zero_of_zero]
  · let i₀ : Fin n := ⟨0, hn⟩
    calc
      (0 : ℝ) = A i₀ i₀ := (hdiag i₀).symm
      _ ≤ matrixMaxEntry A := le_matrixMaxEntry A i₀ i₀

/-- For `1 ≤ n`, `Papers.arxiv_2105_07689.matrixMaxEntry A ≤ c` iff every entry `A i j` is at
most `c`. -/
theorem matrixMaxEntry_le_iff {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} :
    matrixMaxEntry A ≤ c ↔ ∀ i j : Fin n, A i j ≤ c := by
  refine ⟨fun h i j ↦ (le_matrixMaxEntry A i j).trans h, fun h ↦ ?_⟩
  rw [matrixMaxEntry_def]
  refine csSup_le ⟨A ⟨0, hn⟩ ⟨0, hn⟩, (⟨0, hn⟩, ⟨0, hn⟩), rfl⟩ ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact h i j

/-- For `1 ≤ n`, `Papers.arxiv_2105_07689.matrixMaxEntry A = c` iff all entries are at most `c`
and some entry equals `c`. -/
theorem matrixMaxEntry_eq_iff {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} :
    matrixMaxEntry A = c ↔ (∀ i j : Fin n, A i j ≤ c) ∧ ∃ i j : Fin n, A i j = c := by
  refine ⟨fun hc ↦ ⟨(matrixMaxEntry_le_iff hn).mp hc.le, hc ▸ exists_eq_matrixMaxEntry hn A⟩, ?_⟩
  rintro ⟨hle, i, j, hij⟩
  exact le_antisymm ((matrixMaxEntry_le_iff hn).mpr hle) (hij ▸ le_matrixMaxEntry A i j)

end MaxEntry

section AlmostRegularMatrix

/-- A real `n × n` matrix `A` is *almost regular* if it is symmetric, has zero diagonal, strictly
positive off-diagonal entries, and satisfies
`∑_{i < j} (matrixMaxEntry A ^ 2 - A i j ^ 2) < matrixMaxEntry A ^ 2`. -/
def IsAlmostRegularMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ (∀ i : Fin n, A i i = 0) ∧ (∀ i j : Fin n, i ≠ j → 0 < A i j) ∧
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
      (matrixMaxEntry A ^ 2 - A i j ^ 2)) < matrixMaxEntry A ^ 2

/-- Definitional equality for `Papers.arxiv_2105_07689.IsAlmostRegularMatrix`. -/
theorem isAlmostRegularMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsAlmostRegularMatrix A =
      (A.IsSymm ∧ (∀ i : Fin n, A i i = 0) ∧ (∀ i j : Fin n, i ≠ j → 0 < A i j) ∧
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          (matrixMaxEntry A ^ 2 - A i j ^ 2)) < matrixMaxEntry A ^ 2) := by rfl

/-- Characterization of `Papers.arxiv_2105_07689.IsAlmostRegularMatrix`. -/
@[grind =] theorem isAlmostRegularMatrix_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsAlmostRegularMatrix A ↔
      A.IsSymm ∧ (∀ i : Fin n, A i i = 0) ∧ (∀ i j : Fin n, i ≠ j → 0 < A i j) ∧
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          (matrixMaxEntry A ^ 2 - A i j ^ 2)) < matrixMaxEntry A ^ 2 := Iff.rfl

/-- An almost regular matrix is symmetric. -/
theorem IsAlmostRegularMatrix.isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : IsAlmostRegularMatrix A) : A.IsSymm := h.1

/-- An almost regular matrix has zero diagonal. -/
theorem IsAlmostRegularMatrix.diag_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : IsAlmostRegularMatrix A) (i : Fin n) : A i i = 0 := h.2.1 i

/-- An almost regular matrix has strictly positive off-diagonal entries. -/
theorem IsAlmostRegularMatrix.off_diag_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : IsAlmostRegularMatrix A) {i j : Fin n} (hij : i ≠ j) : 0 < A i j := h.2.2.1 i j hij

/-- The defining sum inequality of an almost regular matrix. -/
theorem IsAlmostRegularMatrix.sum_sq_diff_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : IsAlmostRegularMatrix A) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
      (matrixMaxEntry A ^ 2 - A i j ^ 2)) < matrixMaxEntry A ^ 2 := h.2.2.2

/-- Every entry of an almost regular matrix is nonnegative. -/
theorem IsAlmostRegularMatrix.entry_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : IsAlmostRegularMatrix A) (i j : Fin n) : 0 ≤ A i j := by
  by_cases hij : i = j
  · subst hij; exact (h.diag_eq_zero i).ge
  · exact (h.off_diag_pos hij).le

/-- Every entry squared of an almost regular matrix is at most
`Papers.arxiv_2105_07689.matrixMaxEntry A ^ 2`. -/
theorem IsAlmostRegularMatrix.sq_le_matrixMaxEntry_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : IsAlmostRegularMatrix A) (i j : Fin n) : A i j ^ 2 ≤ matrixMaxEntry A ^ 2 := by
  have hnonneg : 0 ≤ A i j := h.entry_nonneg i j
  have hle : A i j ≤ matrixMaxEntry A := le_matrixMaxEntry A i j
  nlinarith

/-- An almost regular matrix has strictly positive
`Papers.arxiv_2105_07689.matrixMaxEntry`. -/
theorem IsAlmostRegularMatrix.matrixMaxEntry_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : IsAlmostRegularMatrix A) : 0 < matrixMaxEntry A := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
      (matrixMaxEntry A ^ 2 - A i j ^ 2) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    exact sub_nonneg.mpr (h.sq_le_matrixMaxEntry_sq i j)
  have hsq_pos : 0 < matrixMaxEntry A ^ 2 := lt_of_le_of_lt hsum_nonneg h.sum_sq_diff_lt
  have hnonneg : 0 ≤ matrixMaxEntry A := matrixMaxEntry_nonneg_of_diag_zero h.diag_eq_zero
  refine lt_of_le_of_ne hnonneg fun h0 ↦ ?_
  rw [← h0, sq, mul_zero] at hsq_pos
  exact lt_irrefl 0 hsq_pos

/-- Every almost regular matrix has dimension at least `2`. -/
theorem IsAlmostRegularMatrix.two_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : IsAlmostRegularMatrix A) : 2 ≤ n := by
  by_contra hlt
  have hlt' : n < 2 := Nat.lt_of_not_le hlt
  have hmax_pos : 0 < matrixMaxEntry A := h.matrixMaxEntry_pos
  rcases n with _ | _ | k
  · rw [matrixMaxEntry_eq_zero_of_zero] at hmax_pos
    exact lt_irrefl 0 hmax_pos
  · have hle : matrixMaxEntry A ≤ 0 := (matrixMaxEntry_le_iff le_rfl).mpr fun i j ↦ by
      have hij : i = j := Subsingleton.elim i j
      rw [hij, h.diag_eq_zero]
    linarith
  · omega

/-- Every almost regular matrix attains `Papers.arxiv_2105_07689.matrixMaxEntry A` at some
strictly ordered pair `i₀ < j₀`. -/
theorem IsAlmostRegularMatrix.exists_pair_lt_eq_matrixMaxEntry {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (h : IsAlmostRegularMatrix A) :
    ∃ i₀ j₀ : Fin n, i₀ < j₀ ∧ A i₀ j₀ = matrixMaxEntry A := by
  have hn1 : 1 ≤ n := by have := h.two_le; omega
  obtain ⟨i, j, hij_eq⟩ := exists_eq_matrixMaxEntry hn1 A
  have hij : i ≠ j := by
    intro heq
    subst heq
    have hpos := h.matrixMaxEntry_pos
    rw [← hij_eq, h.diag_eq_zero] at hpos
    exact lt_irrefl 0 hpos
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨i, j, hlt, hij_eq⟩
  · exact ⟨j, i, hlt, (h.isSymm.apply i j).trans hij_eq⟩

/-! ### Section 3: Decomposition of Almost Regular Matrices (Lemma 3.2) -/

private def upperTriPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)

private noncomputable def deficitPosPairs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Finset (Fin n × Fin n) :=
  @Finset.filter (Fin n × Fin n) (fun p : Fin n × Fin n ↦ A p.1 p.2 < matrixMaxEntry A)
    (Classical.decPred _) (upperTriPairs n)

private lemma mem_deficitPosPairs_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {p : Fin n × Fin n} :
    p ∈ deficitPosPairs A ↔ p.1 < p.2 ∧ A p.1 p.2 < matrixMaxEntry A := by
  change p ∈ @Finset.filter _ _ (Classical.decPred _) (upperTriPairs n) ↔ _
  rw [Finset.mem_filter, upperTriPairs, Finset.mem_filter]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨Finset.mem_univ _, h.1⟩, h.2⟩⟩

private lemma sum_filter_lt_eq_upperTriPairs {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f i j) =
      ∑ p ∈ upperTriPairs n, f p.1 p.2 := by
  rw [upperTriPairs, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]

private lemma card_upperTriPairs (n : ℕ) : (upperTriPairs n).card = n.choose 2 := by
  have h : upperTriPairs n =
      ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
        (fun p ↦ p.1 < p.2) := by
    rw [upperTriPairs, Finset.univ_product_univ]
  rw [h, Finset.card_product_filter_lt, Finset.card_fin]

private lemma card_deficitPosPairs_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsAlmostRegularMatrix A) : (deficitPosPairs A).card < n.choose 2 := by
  obtain ⟨i₀, j₀, hij₀, hmax₀⟩ := hA.exists_pair_lt_eq_matrixMaxEntry
  have hS_ssub : deficitPosPairs A ⊂ upperTriPairs n := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩
    · intro p hp
      rw [upperTriPairs, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (mem_deficitPosPairs_iff.mp hp).1⟩
    · have hmem : (i₀, j₀) ∈ upperTriPairs n :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij₀⟩
      rw [← heq, mem_deficitPosPairs_iff, hmax₀] at hmem
      exact lt_irrefl _ hmem.2
  rw [← card_upperTriPairs n]
  exact Finset.card_lt_card hS_ssub

private lemma sum_upperTriPairs_sq_diff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∑ p ∈ upperTriPairs n, (matrixMaxEntry A ^ 2 - A p.1 p.2 ^ 2)) =
      ∑ p ∈ deficitPosPairs A, (matrixMaxEntry A ^ 2 - A p.1 p.2 ^ 2) := by
  refine (Finset.sum_subset ?_ ?_).symm
  · intro p hp
    rw [upperTriPairs, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (mem_deficitPosPairs_iff.mp hp).1⟩
  · intro p hp hnot
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hnot_lt : ¬ A p.1 p.2 < matrixMaxEntry A :=
      fun h ↦ hnot (mem_deficitPosPairs_iff.mpr ⟨hp_lt, h⟩)
    have heq : A p.1 p.2 = matrixMaxEntry A :=
      le_antisymm (le_matrixMaxEntry A p.1 p.2) (not_lt.mp hnot_lt)
    rw [heq, sub_self]

private lemma dist_sq_almostRegularRealization_lt {n ℓ : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (e : Option {p : Fin n × Fin n // p ∈ deficitPosPairs A} ≃ Fin ℓ)
    {b : ℝ} (hb_nonneg : 0 ≤ b)
    (hb_sq : b ^ 2 = matrixMaxEntry A ^ 2 -
      ∑ p ∈ deficitPosPairs A, (matrixMaxEntry A ^ 2 - A p.1 p.2 ^ 2))
    {bPair : Fin n × Fin n → ℝ}
    (hbPair_nonneg : ∀ p : {p : Fin n × Fin n // p ∈ deficitPosPairs A}, 0 ≤ bPair p.1)
    (hbPair_sq : ∀ p : {p : Fin n × Fin n // p ∈ deficitPosPairs A},
      bPair p.1 ^ 2 = matrixMaxEntry A ^ 2 - A p.1.1 p.1.2 ^ 2)
    (z_opt : Fin n → Option {p : Fin n × Fin n // p ∈ deficitPosPairs A} →
      EuclideanSpace ℝ (Fin n))
    (hz0 : ∀ u, z_opt u none = standardRegularSimplexVerts n b u)
    (hzp : ∀ u p, z_opt u (some p) =
      standardRegularSimplexVerts n (bPair p.1) (if u = p.1.2 then p.1.1 else u))
    (z : Fin n → PiLp 2 (fun _ : Fin ℓ ↦ EuclideanSpace ℝ (Fin n)))
    (hz_eq : ∀ u l, z u l = z_opt u (e.symm l))
    {s t : Fin n} (hst : s < t) : dist (z s) (z t) ^ 2 = A s t ^ 2 := by
  classical
  rw [PiLp.dist_sq_eq_of_L2]
  rw [(Fintype.sum_equiv e (fun x ↦ dist (z s (e x)) (z t (e x)) ^ 2)
    (fun l ↦ dist (z s l) (z t l) ^ 2) (fun _ ↦ rfl)).symm, Fintype.sum_option]
  have h0 : dist (z s (e none)) (z t (e none)) ^ 2 = b ^ 2 := by
    rw [hz_eq s (e none), hz_eq t (e none), e.symm_apply_apply, hz0 s, hz0 t,
      dist_standardRegularSimplexVerts hb_nonneg hst.ne]
  have hp_dist : ∀ p : {p : Fin n × Fin n // p ∈ deficitPosPairs A},
      dist (z s (e (some p))) (z t (e (some p))) ^ 2 =
        if p.1 = (s, t) then 0 else matrixMaxEntry A ^ 2 - A p.1.1 p.1.2 ^ 2 := by
    intro p
    rw [hz_eq s (e (some p)), hz_eq t (e (some p)), e.symm_apply_apply, hzp s p, hzp t p]
    have hp_lt : p.1.1 < p.1.2 := (mem_deficitPosPairs_iff.mp p.2).1
    by_cases hpeq : p.1 = (s, t)
    · simp [hpeq, hst.ne]
    · have hidx_ne : (if s = p.1.2 then p.1.1 else s) ≠ (if t = p.1.2 then p.1.1 else t) := by
        by_cases hs2 : s = p.1.2
        · have ht2 : t ≠ p.1.2 := by rw [← hs2]; exact hst.ne'
          simp only [hs2, ↓reduceIte, ht2]
          exact (lt_trans hp_lt (hs2 ▸ hst)).ne
        · by_cases ht2 : t = p.1.2
          · simp only [hs2, ↓reduceIte, ht2]
            exact fun h_eq ↦ hpeq (Prod.ext h_eq.symm ht2.symm)
          · simp only [hs2, ↓reduceIte, ht2]
            exact hst.ne
      simp only [hpeq, ↓reduceIte]
      rw [dist_standardRegularSimplexVerts (hbPair_nonneg p) hidx_ne, hbPair_sq p]
  simp_rw [hp_dist]
  have hsum_pos : (∑ p : {p : Fin n × Fin n // p ∈ deficitPosPairs A},
        if p.1 = (s, t) then (0 : ℝ) else matrixMaxEntry A ^ 2 - A p.1.1 p.1.2 ^ 2) =
      ∑ p ∈ deficitPosPairs A,
        if p = (s, t) then 0 else matrixMaxEntry A ^ 2 - A p.1 p.2 ^ 2 :=
    Finset.sum_coe_sort (deficitPosPairs A)
      (fun p ↦ if p = (s, t) then (0 : ℝ) else matrixMaxEntry A ^ 2 - A p.1 p.2 ^ 2)
  rw [h0, hsum_pos, hb_sq]
  by_cases hmem : (s, t) ∈ deficitPosPairs A
  · have hterm_split : (∑ p ∈ deficitPosPairs A,
          if p = (s, t) then (0 : ℝ) else matrixMaxEntry A ^ 2 - A p.1 p.2 ^ 2) =
        (∑ p ∈ deficitPosPairs A, (matrixMaxEntry A ^ 2 - A p.1 p.2 ^ 2)) -
          (matrixMaxEntry A ^ 2 - A s t ^ 2) := by
      have hrew : ∀ p ∈ deficitPosPairs A,
          (if p = (s, t) then (0 : ℝ) else matrixMaxEntry A ^ 2 - A p.1 p.2 ^ 2) =
            (matrixMaxEntry A ^ 2 - A p.1 p.2 ^ 2) -
              if p = (s, t) then matrixMaxEntry A ^ 2 - A s t ^ 2 else 0 := by
        intro p _
        by_cases hp : p = (s, t)
        · subst hp; simp
        · simp [hp]
      rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmem))]
    rw [hterm_split]
    ring
  · have hnot : ¬ A s t < matrixMaxEntry A :=
      fun hlt ↦ hmem (mem_deficitPosPairs_iff.mpr ⟨hst, hlt⟩)
    have heq_max : A s t = matrixMaxEntry A :=
      le_antisymm (le_matrixMaxEntry A s t) (not_lt.mp hnot)
    have hsum_same : (∑ p ∈ deficitPosPairs A,
          (if p = (s, t) then (0 : ℝ) else matrixMaxEntry A ^ 2 - A p.1 p.2 ^ 2)) =
        ∑ p ∈ deficitPosPairs A, (matrixMaxEntry A ^ 2 - A p.1 p.2 ^ 2) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpne : p ≠ (s, t) := fun h ↦ hmem (h ▸ hp)
      simp [hpne]
    rw [hsum_same, heq_max]
    ring

/-- Every almost regular `n × n` matrix `A` is realized from an affinely independent subset `Z` of
an `L²` product of `ℓ` regular simplices, with `1 ≤ ℓ ≤ n.choose 2`. -/
theorem IsAlmostRegularMatrix.exists_realizedFrom_prod_regularSimplices {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsAlmostRegularMatrix A) :
    ∃ (ℓ : ℕ) (d : Fin ℓ → ℕ)
      (Δ : ∀ l : Fin ℓ, Set (EuclideanSpace ℝ (Fin (d l)))),
      1 ≤ ℓ ∧ ℓ ≤ n.choose 2 ∧
      (∀ l : Fin ℓ, IsRegularSimplexSet (Δ l)) ∧
      ∃ Z : Set (PiLp 2 (fun l : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d l)))),
        (∀ z ∈ Z, ∀ l : Fin ℓ, z l ∈ Δ l) ∧
        IsSimplexSet Z ∧ MatrixRealizedFrom A Z := by
  classical
  let S_pos := deficitPosPairs A
  let P_pos := {p : Fin n × Fin n // p ∈ S_pos}
  let ℓ : ℕ := 1 + S_pos.card
  have hℓ_one : 1 ≤ ℓ := by omega
  have hℓ_choose : ℓ ≤ n.choose 2 := by
    have hlt_card : S_pos.card < n.choose 2 := card_deficitPosPairs_lt hA
    omega
  let eCard : Fintype.card (Option P_pos) = ℓ := by
    rw [Fintype.card_option, Fintype.card_coe]
    dsimp [ℓ]
    omega
  let e : Option P_pos ≃ Fin ℓ := Fintype.equivFinOfCardEq eCard
  let sum_pos : ℝ := ∑ p ∈ S_pos, (matrixMaxEntry A ^ 2 - A p.1 p.2 ^ 2)
  have hsum_eq : sum_pos = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
      (matrixMaxEntry A ^ 2 - A i j ^ 2) := by
    rw [sum_filter_lt_eq_upperTriPairs (fun i j ↦ matrixMaxEntry A ^ 2 - A i j ^ 2),
      sum_upperTriPairs_sq_diff A]
  have hsum_lt : sum_pos < matrixMaxEntry A ^ 2 := hsum_eq ▸ hA.sum_sq_diff_lt
  let b : ℝ := Real.sqrt (matrixMaxEntry A ^ 2 - sum_pos)
  have hb_sq : b ^ 2 = matrixMaxEntry A ^ 2 - sum_pos :=
    Real.sq_sqrt (sub_nonneg.mpr hsum_lt.le)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr hsum_lt)
  let bPair : Fin n × Fin n → ℝ := fun p ↦ Real.sqrt (matrixMaxEntry A ^ 2 - A p.1 p.2 ^ 2)
  have hbPair_pos : ∀ p : P_pos, 0 < bPair p.1 := by
    intro p
    have hp_lt : A p.1.1 p.1.2 < matrixMaxEntry A := (mem_deficitPosPairs_iff.mp p.2).2
    have hp_nonneg : 0 ≤ A p.1.1 p.1.2 := hA.entry_nonneg p.1.1 p.1.2
    exact Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith))
  have hbPair_sq : ∀ p : P_pos, bPair p.1 ^ 2 = matrixMaxEntry A ^ 2 - A p.1.1 p.1.2 ^ 2 :=
    fun p ↦ Real.sq_sqrt (sub_nonneg.mpr (hA.sq_le_matrixMaxEntry_sq p.1.1 p.1.2))
  let Δ_opt : Option P_pos → Set (EuclideanSpace ℝ (Fin n))
    | none => standardRegularSimplexSet n b
    | some p =>
      (standardRegularSimplexVerts n (bPair p.1)) '' {k : Fin n | k ≠ p.1.2}
  let Δ : Fin ℓ → Set (EuclideanSpace ℝ (Fin n)) := fun l ↦ Δ_opt (e.symm l)
  have hΔ_reg : ∀ l : Fin ℓ, IsRegularSimplexSet (Δ l) := by
    intro l
    dsimp [Δ]
    cases e.symm l with
    | none =>
      exact isRegularSimplexSet_standardRegularSimplexSet n hb_pos
    | some p =>
      have hstd := isRegularSimplexSet_standardRegularSimplexSet n (hbPair_pos p)
      have hsub : Δ_opt (some p) ⊆ standardRegularSimplexSet n (bPair p.1) := by
        rintro _ ⟨k, _, rfl⟩
        exact mem_standardRegularSimplexSet_iff.mpr ⟨k, rfl⟩
      refine isRegularSimplexSet_iff.mpr ⟨hstd.isSimplexSet.mono hsub, ?_⟩
      obtain ⟨α, hα⟩ := (isRegularSimplexSet_iff.mp hstd).2
      exact ⟨α, fun x hx y hy hxy ↦ hα x (hsub hx) y (hsub hy) hxy⟩
  let z_opt : Fin n → Option P_pos → EuclideanSpace ℝ (Fin n)
    | s, none => standardRegularSimplexVerts n b s
    | s, some p =>
      standardRegularSimplexVerts n (bPair p.1) (if s = p.1.2 then p.1.1 else s)
  let z : Fin n → PiLp 2 (fun _ : Fin ℓ ↦ EuclideanSpace ℝ (Fin n)) :=
    fun s ↦ WithLp.toLp 2 (fun l ↦ z_opt s (e.symm l))
  have hz_mem : ∀ s : Fin n, ∀ l : Fin ℓ, z s l ∈ Δ l := by
    intro s l
    change z_opt s (e.symm l) ∈ Δ_opt (e.symm l)
    cases e.symm l with
    | none => exact mem_standardRegularSimplexSet_iff.mpr ⟨s, rfl⟩
    | some p =>
      have hp_lt : p.1.1 < p.1.2 := (mem_deficitPosPairs_iff.mp p.2).1
      have hne_idx : (if s = p.1.2 then p.1.1 else s) ≠ p.1.2 := by
        split_ifs with hs
        · exact hp_lt.ne
        · exact hs
      exact ⟨if s = p.1.2 then p.1.1 else s, hne_idx, rfl⟩
  have hz_ind : AffineIndependent ℝ z := by
    let proj0 : PiLp 2 (fun _ : Fin ℓ ↦ EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
        EuclideanSpace ℝ (Fin n) :=
      (PiLp.projₗ 2 (fun _ : Fin ℓ ↦ EuclideanSpace ℝ (Fin n)) (e none)).toAffineMap
    have hcomp : proj0 ∘ z = standardRegularSimplexVerts n b := by
      ext s k
      change (z s (e none)) k = (standardRegularSimplexVerts n b s) k
      simp [z, e.symm_apply_apply, z_opt]
    have hstd_ind := affineIndependent_standardRegularSimplexVerts (n := n) hb_pos
    exact AffineIndependent.of_comp proj0 (hcomp.symm ▸ hstd_ind)
  have hz_real : MatrixRealizedBy A z := by
    intro s t
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact (sq_eq_sq₀ dist_nonneg (hA.entry_nonneg s t)).mp
        (dist_sq_almostRegularRealization_lt e hb_pos.le hb_sq
          (fun p ↦ (hbPair_pos p).le) hbPair_sq z_opt (fun _ ↦ rfl) (fun _ _ ↦ rfl)
          z (fun _ _ ↦ rfl) hst)
    · rw [dist_self, hA.diag_eq_zero s]
    · rw [dist_comm, hA.isSymm.apply t s]
      exact (sq_eq_sq₀ dist_nonneg (hA.entry_nonneg t s)).mp
        (dist_sq_almostRegularRealization_lt e hb_pos.le hb_sq
          (fun p ↦ (hbPair_pos p).le) hbPair_sq z_opt (fun _ ↦ rfl) (fun _ _ ↦ rfl)
          z (fun _ _ ↦ rfl) hts)
  refine ⟨ℓ, fun _ ↦ n, Δ, hℓ_one, hℓ_choose, hΔ_reg, Set.range z, ?_,
    isSimplexSet_iff.mpr ⟨Set.finite_range z, hz_ind.range⟩, z, rfl, hz_real⟩
  rintro _ ⟨s, rfl⟩ l
  exact hz_mem s l

end AlmostRegularMatrix

/-! ### Section 4: Almost Regular Simplices into `m`-Regular Polygonal Tori -/

section AlmostRegularSimplex

/-- A subset `Z ⊆ E` is an *almost regular simplex* if it realizes some almost regular matrix. -/
def IsAlmostRegularSimplex {E : Type*} [PseudoMetricSpace E] (Z : Set E) : Prop :=
  ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsAlmostRegularMatrix A ∧ MatrixRealizedFrom A Z

/-- Definitional equality for `Papers.arxiv_2105_07689.IsAlmostRegularSimplex`. -/
theorem isAlmostRegularSimplex_def {E : Type*} [PseudoMetricSpace E] (Z : Set E) :
    IsAlmostRegularSimplex Z =
      (∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
        IsAlmostRegularMatrix A ∧ MatrixRealizedFrom A Z) := by
  rfl

/-- Characterization of `Papers.arxiv_2105_07689.IsAlmostRegularSimplex`. -/
@[grind =] theorem isAlmostRegularSimplex_iff {E : Type*} [PseudoMetricSpace E] {Z : Set E} :
    IsAlmostRegularSimplex Z ↔
      ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
        IsAlmostRegularMatrix A ∧ MatrixRealizedFrom A Z :=
  Iff.rfl

/-- Every almost regular simplex is finite. -/
theorem IsAlmostRegularSimplex.finite {E : Type*} [PseudoMetricSpace E] {Z : Set E}
    (hZ : IsAlmostRegularSimplex Z) : Z.Finite := by
  rcases hZ with ⟨_, _, _, hreal⟩
  exact hreal.finite

/-- Every almost regular simplex is nonempty. -/
theorem IsAlmostRegularSimplex.nonempty {E : Type*} [PseudoMetricSpace E] {Z : Set E}
    (hZ : IsAlmostRegularSimplex Z) : Z.Nonempty := by
  rcases hZ with ⟨_, _, hA, hreal⟩
  exact hreal.nonempty (by have := hA.two_le; omega)

/-- Every almost regular simplex in a real inner product torsor is a simplex set (finite and
affinely independent). -/
theorem IsAlmostRegularSimplex.isSimplexSet {E P : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [PseudoMetricSpace P] [NormedAddTorsor E P]
    {Z : Set P} (hZ : IsAlmostRegularSimplex Z) : IsSimplexSet Z := by
  classical
  rcases hZ with ⟨n, A, hA, z, rfl, hz⟩
  obtain ⟨ℓ, d, Δ, _, _, _, Z', _, hZ'_sim, z', rfl, hz'⟩ :=
    hA.exists_realizedFrom_prod_regularSimplices
  have hz_inj : Function.Injective z := hz.injective_of_pos fun i j hij ↦ hA.off_diag_pos hij
  have hz'_inj : Function.Injective z' := hz'.injective_of_pos fun i j hij ↦ hA.off_diag_pos hij
  let e1 : Fin n ≃ Set.range z := Equiv.ofBijective
    (fun i ↦ ⟨z i, Set.mem_range_self i⟩)
    ⟨fun i j h ↦ hz_inj (Subtype.ext_iff.mp h),
     fun ⟨_, i, rfl⟩ ↦ ⟨i, rfl⟩⟩
  let e2 : Fin n ≃ Set.range z' := Equiv.ofBijective
    (fun i ↦ ⟨z' i, Set.mem_range_self i⟩)
    ⟨fun i j h ↦ hz'_inj (Subtype.ext_iff.mp h),
     fun ⟨_, i, rfl⟩ ↦ ⟨i, rfl⟩⟩
  let e : Set.range z' ≃ Set.range z := e2.symm.trans e1
  refine isSimplexSet_of_equiv_dist hZ'_sim (Set.finite_range z) e fun a b ↦ ?_
  obtain ⟨i, ha⟩ := e2.surjective a
  obtain ⟨j, hb⟩ := e2.surjective b
  subst ha hb
  have hea : (e (e2 i) : P) = z i := by
    dsimp [e]
    rw [e2.symm_apply_apply]
    rfl
  have heb : (e (e2 j) : P) = z j := by
    dsimp [e]
    rw [e2.symm_apply_apply]
    rfl
  rw [hea, heb]
  change dist (z i) (z j) = dist (z' i) (z' j)
  rw [hz.apply i j, hz'.apply i j]

/-- Every almost regular simplex embeds isometrically into an `m`-regular polygonal torus for
every `m ≥ 2`. -/
theorem IsAlmostRegularSimplex.embedsInto_mRegularPolygonalTorus {E : Type*}
    [PseudoMetricSpace E] {Z : Set E} (hZ : IsAlmostRegularSimplex Z) {m : ℕ} (hm : 2 ≤ m) :
    ∃ (N : ℕ) (T : Set (EuclideanSpace ℝ (Fin (2 * N)))),
      IsMRegularPolygonalTorus m T ∧ EmbedsInto Z T := by
  classical
  rcases hZ with ⟨n, A, hA, hZ_real⟩
  obtain ⟨ℓ, d, Δ, hℓ, _, hΔ, Z', hZ'_mem, _, hZ'_real⟩ :=
    hA.exists_realizedFrom_prod_regularSimplices
  have hZZ' : EmbedsInto Z Z' := hZ_real.embedsInto hZ'_real
  have hfac : ∀ l : Fin ℓ, ∃ r : ℝ,
      IsMRRegularPolygonalTorus m r (modelMRRegularTorus (max 1 (Δ l).ncard) m r) ∧
        EmbedsInto (Δ l) (modelMRRegularTorus (max 1 (Δ l).ncard) m r) := by
    intro l
    obtain ⟨r, _, hT, hE⟩ := (hΔ l).embedsInto_modelMRRegularTorus hm
    exact ⟨r, hT, hE⟩
  choose r hT_mr hEmbed_l using hfac
  let k : Fin ℓ → ℕ := fun l ↦ max 1 (Δ l).ncard
  let S : ∀ l : Fin ℓ, Fin (k l) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun l _ ↦ modelRegularPolygon m (r l)
  have hS_mreg : ∀ l : Fin ℓ, IsMRegularPolygonalTorus m (planarProduct (S l)) := by
    intro l
    rw [← modelMRRegularTorus_def (k l) m (r l)]
    exact (hT_mr l).isMRegularPolygonalTorus
  have hg : ∀ l : Fin ℓ, ∃ g : Δ l → modelMRRegularTorus (k l) m (r l),
      ∀ a b : Δ l, dist (g a : EuclideanSpace ℝ (Fin (2 * k l))) (g b) =
        dist (a : EuclideanSpace ℝ (Fin (d l))) b :=
    fun l ↦ (embedsInto_iff_exists_map _ _).mp (hEmbed_l l)
  choose g hg_dist using hg
  let f : ∀ l : Fin ℓ, Z' → EuclideanSpace ℝ (Fin (2 * k l)) :=
    fun l z ↦ (g l ⟨z.1 l, hZ'_mem z.1 z.2 l⟩).1
  have hf_mem : ∀ l (z : Z'), f l z ∈ planarProduct (S l) := by
    intro l z
    rw [← modelMRRegularTorus_def (k l) m (r l)]
    exact (g l ⟨z.1 l, hZ'_mem z.1 z.2 l⟩).2
  have hf_dist : ∀ z w : Z',
      ∑ l : Fin ℓ, dist (f l z) (f l w) ^ 2 =
        dist (z : PiLp 2 (fun l : Fin ℓ ↦ EuclideanSpace ℝ (Fin (d l)))) w ^ 2 := by
    intro z w
    rw [PiLp.dist_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hg_dist l ⟨z.1 l, hZ'_mem z.1 z.2 l⟩ ⟨w.1 l, hZ'_mem w.1 w.2 l⟩]
  have hZ'T : EmbedsInto Z' (planarProduct (fun i : Fin (∑ l, k l) ↦
      S (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2)) :=
    embedsInto_planarProduct_flatten f hf_mem hf_dist
  exact ⟨∑ l, k l, _, isMRegularPolygonalTorus_flatten hℓ hS_mreg, hZZ'.trans hZ'T⟩

end AlmostRegularSimplex

/-! ### Section 5: Concrete Positive and Negative Benchmarks -/

section Benchmarks

/-- Positive `3 × 3` benchmark distance matrix with off-diagonal lengths `(10, 10, 9.9)`. -/
noncomputable def benchmarkAlmostRegularMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0 else if i.1 + j.1 = 3 then (99 / 10 : ℝ) else 10

/-- `Papers.arxiv_2105_07689.benchmarkAlmostRegularMatrix` satisfies
`Papers.arxiv_2105_07689.IsAlmostRegularMatrix`. -/
theorem isAlmostRegularMatrix_benchmarkAlmostRegularMatrix :
    IsAlmostRegularMatrix benchmarkAlmostRegularMatrix := by
  have hsymm : benchmarkAlmostRegularMatrix.IsSymm := by
    refine Matrix.IsSymm.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [benchmarkAlmostRegularMatrix]
  have hdiag : ∀ i : Fin 3, benchmarkAlmostRegularMatrix i i = 0 := by
    intro i; fin_cases i <;> simp [benchmarkAlmostRegularMatrix]
  have hoff : ∀ i j : Fin 3, i ≠ j → 0 < benchmarkAlmostRegularMatrix i j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [benchmarkAlmostRegularMatrix]
  have hmax : matrixMaxEntry benchmarkAlmostRegularMatrix = 10 := by
    refine (matrixMaxEntry_eq_iff (by decide : 1 ≤ 3)).mpr ⟨fun i j ↦ ?_, 0, 1, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [benchmarkAlmostRegularMatrix] <;> norm_num
    · simp [benchmarkAlmostRegularMatrix]
  refine ⟨hsymm, hdiag, hoff, ?_⟩
  rw [hmax, Fin.sum_univ_three]
  have h0 : (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (0 : Fin 3) < j),
      ((10 : ℝ) ^ 2 - benchmarkAlmostRegularMatrix 0 j ^ 2)) = 0 := by
    have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ (0 : Fin 3) < j) = {1, 2} := by decide
    rw [hfilt, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp [benchmarkAlmostRegularMatrix]
  have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (1 : Fin 3) < j),
      ((10 : ℝ) ^ 2 - benchmarkAlmostRegularMatrix 1 j ^ 2)) =
      (10 : ℝ) ^ 2 - (99 / 10 : ℝ) ^ 2 := by
    have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ (1 : Fin 3) < j) = {2} := by decide
    rw [hfilt, Finset.sum_singleton]
    simp [benchmarkAlmostRegularMatrix]
  have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (2 : Fin 3) < j),
      ((10 : ℝ) ^ 2 - benchmarkAlmostRegularMatrix 2 j ^ 2)) = 0 := by
    have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ (2 : Fin 3) < j) = ∅ := by decide
    rw [hfilt, Finset.sum_empty]
  rw [h0, h1, h2]
  norm_num

/-- Negative `3 × 3` benchmark distance matrix with off-diagonal lengths `(10, 7, 7)` (satisfying
the triangle inequality yet failing `Papers.arxiv_2105_07689.IsAlmostRegularMatrix`). -/
noncomputable def benchmarkNonAlmostRegularMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0 else if i.1 + j.1 = 1 then 10 else 7

/-- `Papers.arxiv_2105_07689.benchmarkNonAlmostRegularMatrix` fails
`Papers.arxiv_2105_07689.IsAlmostRegularMatrix`. -/
theorem not_isAlmostRegularMatrix_benchmarkNonAlmostRegularMatrix :
    ¬ IsAlmostRegularMatrix benchmarkNonAlmostRegularMatrix := by
  intro h
  have hmax : matrixMaxEntry benchmarkNonAlmostRegularMatrix = 10 := by
    refine (matrixMaxEntry_eq_iff (by decide : 1 ≤ 3)).mpr ⟨fun i j ↦ ?_, 0, 1, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [benchmarkNonAlmostRegularMatrix] <;> norm_num
    · simp [benchmarkNonAlmostRegularMatrix]
  have hlt := h.sum_sq_diff_lt
  rw [hmax, Fin.sum_univ_three] at hlt
  have h0 : (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (0 : Fin 3) < j),
      ((10 : ℝ) ^ 2 - benchmarkNonAlmostRegularMatrix 0 j ^ 2)) = (10 : ℝ) ^ 2 - 7 ^ 2 := by
    have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ (0 : Fin 3) < j) = {1, 2} := by decide
    rw [hfilt, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp [benchmarkNonAlmostRegularMatrix]
  have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (1 : Fin 3) < j),
      ((10 : ℝ) ^ 2 - benchmarkNonAlmostRegularMatrix 1 j ^ 2)) = (10 : ℝ) ^ 2 - 7 ^ 2 := by
    have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ (1 : Fin 3) < j) = {2} := by decide
    rw [hfilt, Finset.sum_singleton]
    simp [benchmarkNonAlmostRegularMatrix]
  have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (2 : Fin 3) < j),
      ((10 : ℝ) ^ 2 - benchmarkNonAlmostRegularMatrix 2 j ^ 2)) = 0 := by
    have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ (2 : Fin 3) < j) = ∅ := by decide
    rw [hfilt, Finset.sum_empty]
  rw [h0, h1, h2] at hlt
  norm_num at hlt

/-- Explicit `3`-point almost regular triangle in `ℝ²` realizing
`Papers.arxiv_2105_07689.benchmarkAlmostRegularMatrix` with side lengths `(10, 10, 9.9)`. -/
noncomputable def benchmarkAlmostRegularTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[0, Real.sqrt (100 - (99 / 20 : ℝ) ^ 2)], !₂[-(99 / 20 : ℝ), 0], !₂[(99 / 20 : ℝ), 0]}

/-- `Papers.arxiv_2105_07689.benchmarkAlmostRegularTriangle` is a concrete nondegenerate
`Papers.arxiv_2105_07689.IsAlmostRegularSimplex` in `ℝ²`. -/
theorem isAlmostRegularSimplex_benchmarkAlmostRegularTriangle :
    IsAlmostRegularSimplex benchmarkAlmostRegularTriangle := by
  let p0 : EuclideanSpace ℝ (Fin 2) := !₂[0, Real.sqrt (100 - (99 / 20 : ℝ) ^ 2)]
  let p1 : EuclideanSpace ℝ (Fin 2) := !₂[-(99 / 20 : ℝ), 0]
  let p2 : EuclideanSpace ℝ (Fin 2) := !₂[(99 / 20 : ℝ), 0]
  let z : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p0, p1, p2]
  have hrange : Set.range z = benchmarkAlmostRegularTriangle := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, benchmarkAlmostRegularTriangle,
      Set.mem_insert_iff, Set.mem_singleton_iff, z, p0, p1, p2]
    tauto
  have hnonneg : (0 : ℝ) ≤ 100 - (99 / 20 : ℝ) ^ 2 := by norm_num
  have h01 : dist p0 p1 = 10 := by
    refine (sq_eq_sq₀ dist_nonneg (by norm_num)).mp ?_
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs,
      p0, p1, zero_sub, sub_zero, neg_sq, Real.sq_sqrt hnonneg]
    norm_num
  have h02 : dist p0 p2 = 10 := by
    refine (sq_eq_sq₀ dist_nonneg (by norm_num)).mp ?_
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs,
      p0, p2, zero_sub, sub_zero, neg_sq, Real.sq_sqrt hnonneg]
    norm_num
  have h12 : dist p1 p2 = (99 / 10 : ℝ) := by
    refine (sq_eq_sq₀ dist_nonneg (by norm_num)).mp ?_
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs,
      p1, p2]
    norm_num
  have h10 : dist p1 p0 = 10 := (dist_comm p1 p0).trans h01
  have h20 : dist p2 p0 = 10 := (dist_comm p2 p0).trans h02
  have h21 : dist p2 p1 = (99 / 10 : ℝ) := (dist_comm p2 p1).trans h12
  refine ⟨3, benchmarkAlmostRegularMatrix, isAlmostRegularMatrix_benchmarkAlmostRegularMatrix,
    z, hrange, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [z, benchmarkAlmostRegularMatrix, h01, h02, h12, h10, h20, h21]

/-- `Papers.arxiv_2105_07689.benchmarkAlmostRegularTriangle` is a concrete affinely independent
simplex set in `ℝ²`. -/
theorem isSimplexSet_benchmarkAlmostRegularTriangle :
    IsSimplexSet benchmarkAlmostRegularTriangle :=
  isAlmostRegularSimplex_benchmarkAlmostRegularTriangle.isSimplexSet

/-- `Papers.arxiv_2105_07689.benchmarkAlmostRegularTriangle` embeds isometrically into a
`3`-regular polygonal torus. -/
theorem benchmarkAlmostRegularTriangle_embedsInto_threeRegularTorus :
    ∃ (N : ℕ) (T : Set (EuclideanSpace ℝ (Fin (2 * N)))),
      IsMRegularPolygonalTorus 3 T ∧ EmbedsInto benchmarkAlmostRegularTriangle T :=
  isAlmostRegularSimplex_benchmarkAlmostRegularTriangle.embedsInto_mRegularPolygonalTorus
    (by decide : 2 ≤ 3)

end Benchmarks

end Papers.arxiv_2105_07689

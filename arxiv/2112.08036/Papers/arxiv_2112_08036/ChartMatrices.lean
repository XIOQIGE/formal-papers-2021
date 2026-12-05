module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarjick Bakshi, "Smooth torus quotients of
   Richardson varieties in the Grassmannian", arXiv:2112.08036,
   https://arxiv.org/abs/2112.08036, DOI: https://doi.org/10.1142/s0219498825501245. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVarieties.PluckerIdeal
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import TauCeti.LinearAlgebra.Matrix.LDU.Coordinates

import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# Grassmannian Chart Matrices, Unipotent Sections, and Parabolic/Big-Cell Coordinate Rings

Matrix and coordinate-ring foundations on a standard Grassmannian affine chart
`U_{I₀} = Spec(K[X])`, where `X = Module.Grassmannian.PluckerChartIdx I₀` is the `k × (n - k)`
matrix coordinate index set for `I₀ : Set.powersetCard (Fin n) k` over a commutative ring `K`.

## Main declarations

- `chartMat`, `colBlock`, `chartCoords`, `normalizeCoords`, `selectorMat`, `sectionMat`,
  `sectionMat_mul_neg`, `det_sectionMat`: chart matrices, normalization, and unipotent `n × n`
  section matrices.
- `IsParabolic`, `parabolicTopBlock`, `ParabolicIdx`, `ParabolicRing`, `univParabolic`,
  `parabolicEval`: parabolic matrices, determinant factorization, and the standard smooth coordinate
  ring `ParabolicRing K I₀`.
- `LowerUnipIdx`, `UpperTriIdx`, `BigCellRing`, `univLower`, `univUpper`, `univBigCell`,
  `bigCellEval`: the standard smooth big-cell coordinate ring `BigCellRing K n` and universal
  triangular matrices.
- `IsUpperTriInvariant`, `IsLowerTriInvariant`: upper- and lower-triangular chart-invariance
  predicates for ideals in `K[X]`.

## Source correspondence

- Sarjick Bakshi, *Smooth torus quotients of Richardson varieties in the Grassmannian*
  (`arXiv:2112.08036`), Section 3: matrix and group-coordinate
  foundations for affine big-cell transversality on Grassmannian charts.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_08036

open scoped Matrix
open OrderDual

universe u

/-! ### Matrix determinant and inverse transfer helpers -/

section MatrixHelpers

/-- Convert any `AlgHom` between commutative rings into a `RingHom` with respect to their
`CommRing` instances, bypassing `Semiring` vs `CommRing` instance diamonds on tensor products
and localizations. -/
def algHomToCommRingHom {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) : R →+* S where
  toFun := f
  map_one' := map_one f
  map_mul' := map_mul f
  map_zero' := map_zero f
  map_add' := map_add f

@[simp]
theorem algHomToCommRingHom_apply {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (x : R) :
    algHomToCommRingHom f x = f x := by
  rw [algHomToCommRingHom]; rfl

@[simp]
theorem coe_algHomToCommRingHom {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) :
    ⇑(algHomToCommRingHom f) = ⇑f := by
  ext x; exact algHomToCommRingHom_apply f x

/-- Compatibility of matrix determinant with any `K`-algebra homomorphism between commutative
rings, bypassing `Semiring` vs `CommRing` diamond checks on tensor products and localizations. -/
theorem map_det_of_algHom {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m R) :
    f M.det = (M.map f).det := by
  simpa [algHomToCommRingHom] using RingHom.map_det (algHomToCommRingHom f) M

/-- Image of a matrix with unit determinant under any `K`-algebra homomorphism has unit
determinant. -/
theorem isUnit_det_map_of_algHom {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m R} (hM : IsUnit M.det) :
    IsUnit (M.map f).det := by
  rw [← map_det_of_algHom f M]
  exact hM.map (algHomToCommRingHom f)

/-- Any `K`-algebra homomorphism between commutative rings commutes with matrix inversion for
matrices of unit determinant. -/
theorem map_inv_of_algHom {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m R} (hM : IsUnit M.det) :
    (M.map f)⁻¹ = M⁻¹.map f := by
  let g := algHomToCommRingHom f
  apply Matrix.inv_eq_right_inv
  change M.map g * M⁻¹.map g = 1
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv M hM, Matrix.map_one g (map_zero g) (map_one g)]

/-- If `M` has unit determinant over a commutative ring, then `M⁻¹` also has unit determinant. -/
theorem isUnit_det_inv_of_isUnit_det {R : Type*} [CommRing R] {m : Type*} [Fintype m]
    [DecidableEq m] {M : Matrix m m R} (hM : IsUnit M.det) : IsUnit M⁻¹.det :=
  isUnit_iff_exists_inv.mpr ⟨M.det, by
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul M hM, Matrix.det_one]⟩

end MatrixHelpers

/-! ### Chart matrices, coordinate extraction, and unipotent sections -/

section ChartAndSection

variable {k n : ℕ} (I₀ : Set.powersetCard (Fin n) k)

private abbrev chartIdxFin (s : Fin k) : Fin n :=
  Set.powersetCard.ofFinEmbEquiv.symm I₀ s

private theorem chartIdxFin_mem (s : Fin k) : chartIdxFin I₀ s ∈ (I₀ : Finset (Fin n)) := by
  rw [Set.powersetCard.mem_coe_iff, ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
  exact ⟨s, rfl⟩

private theorem chartIdxFin_injective : Function.Injective (chartIdxFin I₀) :=
  (Set.powersetCard.ofFinEmbEquiv.symm I₀).injective

private theorem mem_iff_exists_chartIdxFin (i : Fin n) :
    i ∈ (I₀ : Finset (Fin n)) ↔ ∃ s : Fin k, chartIdxFin I₀ s = i := by
  rw [Set.powersetCard.mem_coe_iff, ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
  rfl

/-- The `k × n` normalized chart matrix associated with coordinates
`φ : Module.Grassmannian.PluckerChartIdx I₀ → R`: identity on columns `I₀` and `φ (s, q)` on
columns `q ∉ I₀`. -/
noncomputable def chartMat {R : Type*} [Zero R] [One R]
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) : Matrix (Fin k) (Fin n) R := by
  classical
  exact Matrix.of fun s j ↦
    if hj : j ∉ (I₀ : Finset (Fin n)) then φ (s, ⟨j, hj⟩)
    else if Set.powersetCard.ofFinEmbEquiv.symm I₀ s = j then 1 else 0

/-- Definitional formula for `chartMat I₀ φ s j`. -/
theorem chartMat_def {R : Type*} [Zero R] [One R]
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) (s : Fin k) (j : Fin n)
    [Decidable (j ∉ (I₀ : Finset (Fin n)))] :
    chartMat I₀ φ s j =
      if hj : j ∉ (I₀ : Finset (Fin n)) then φ (s, ⟨j, hj⟩)
      else if Set.powersetCard.ofFinEmbEquiv.symm I₀ s = j then 1 else 0 := by
  rw [chartMat, Matrix.of_apply]; congr

@[simp]
theorem chartMat_apply_notMem {R : Type*} [Zero R] [One R]
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) (s : Fin k)
    (q : {q : Fin n // q ∉ (I₀ : Finset (Fin n))}) :
    chartMat I₀ φ s q.1 = φ (s, q) := by
  classical
  rw [chartMat_def]; simp only [q.2, not_false_eq_true, ↓reduceDIte]

@[simp]
theorem chartMat_apply_ofFinEmbEquiv_symm {R : Type*} [Zero R] [One R]
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) (s t : Fin k) :
    chartMat I₀ φ s (Set.powersetCard.ofFinEmbEquiv.symm I₀ t) = if s = t then 1 else 0 := by
  classical
  have hmem : chartIdxFin I₀ t ∈ (I₀ : Finset (Fin n)) := chartIdxFin_mem I₀ t
  rw [chartMat_def]
  simp only [hmem, not_true_eq_false, ↓reduceDIte,
    (Set.powersetCard.ofFinEmbEquiv.symm I₀).injective.eq_iff]

@[simp]
theorem chartMat_map {R S : Type*} [Zero R] [One R] [Zero S] [One S]
    {F : Type*} [FunLike F R S] [ZeroHomClass F R S] [OneHomClass F R S] (f : F)
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) :
    (chartMat I₀ φ).map f = chartMat I₀ (f ∘ φ) := by
  classical
  ext s j
  rw [Matrix.map_apply, chartMat_def, chartMat_def]
  by_cases h1 : j ∉ (I₀ : Finset (Fin n))
  · simp [h1]
  · by_cases h2 : Set.powersetCard.ofFinEmbEquiv.symm I₀ s = j <;> simp [h1, h2]

theorem chartMat_map_algHom {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) :
    (chartMat I₀ φ).map f = chartMat I₀ (f ∘ φ) :=
  chartMat_map I₀ (algHomToCommRingHom f) φ

/-- The `k × k` block of a `k × n` matrix `M` on columns indexed by `I₀`. -/
def colBlock {R : Type*} (M : Matrix (Fin k) (Fin n) R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun s t ↦ M s (Set.powersetCard.ofFinEmbEquiv.symm I₀ t)

@[simp]
theorem colBlock_apply {R : Type*} (M : Matrix (Fin k) (Fin n) R) (s t : Fin k) :
    colBlock I₀ M s t = M s (Set.powersetCard.ofFinEmbEquiv.symm I₀ t) := by
  rw [colBlock, Matrix.of_apply]

@[simp]
theorem colBlock_chartMat {R : Type*} [Zero R] [One R]
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) :
    colBlock I₀ (chartMat I₀ φ) = 1 := by
  ext s t; simp [Matrix.one_apply]

@[simp]
theorem colBlock_mul {R : Type*} [Semiring R] (A : Matrix (Fin k) (Fin k) R)
    (M : Matrix (Fin k) (Fin n) R) :
    colBlock I₀ (A * M) = A * colBlock I₀ M := by
  ext s t; simp [Matrix.mul_apply]

@[simp]
theorem colBlock_map {R S : Type*} (f : R → S) (M : Matrix (Fin k) (Fin n) R) :
    colBlock I₀ (M.map f) = (colBlock I₀ M).map f := by
  ext s t; simp

/-- Extract the `PluckerChartIdx I₀` coordinates from a `k × n` matrix `M`. -/
def chartCoords {R : Type*} (M : Matrix (Fin k) (Fin n) R) :
    Module.Grassmannian.PluckerChartIdx I₀ → R :=
  fun p ↦ M p.1 p.2.1

@[simp]
theorem chartCoords_apply {R : Type*} (M : Matrix (Fin k) (Fin n) R)
    (p : Module.Grassmannian.PluckerChartIdx I₀) :
    chartCoords I₀ M p = M p.1 p.2.1 := by
  rw [chartCoords]

@[simp]
theorem chartCoords_chartMat {R : Type*} [Zero R] [One R]
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) :
    chartCoords I₀ (chartMat I₀ φ) = φ := by
  ext ⟨s, q⟩; simp

theorem chartMat_chartCoords {R : Type*} [Zero R] [One R] {M : Matrix (Fin k) (Fin n) R}
    (hM : colBlock I₀ M = 1) :
    chartMat I₀ (chartCoords I₀ M) = M := by
  classical
  ext s j
  rw [chartMat_def]
  by_cases hj : j ∉ (I₀ : Finset (Fin n))
  · simp [hj]
  · rw [dite_eq_right hj]; push Not at hj
    obtain ⟨t, rfl⟩ := (mem_iff_exists_chartIdxFin I₀ j).mp hj
    have hst := congrFun (congrFun hM s) t
    rw [colBlock_apply, Matrix.one_apply] at hst
    simp [(chartIdxFin_injective I₀).eq_iff, hst]

/-- Normalize a `k × n` matrix `M` by left-multiplying by `(colBlock I₀ M)⁻¹` and extracting its
complementary chart coordinates. -/
noncomputable def normalizeCoords {R : Type*} [CommRing R] (M : Matrix (Fin k) (Fin n) R) :
    Module.Grassmannian.PluckerChartIdx I₀ → R :=
  chartCoords I₀ ((colBlock I₀ M)⁻¹ * M)

/-- Definitional formula for `normalizeCoords`. -/
theorem normalizeCoords_def {R : Type*} [CommRing R] (M : Matrix (Fin k) (Fin n) R) :
    normalizeCoords I₀ M = chartCoords I₀ ((colBlock I₀ M)⁻¹ * M) := by
  rw [normalizeCoords]

theorem chartMat_normalizeCoords {R : Type*} [CommRing R] {M : Matrix (Fin k) (Fin n) R}
    (hM : IsUnit (colBlock I₀ M).det) :
    chartMat I₀ (normalizeCoords I₀ M) = (colBlock I₀ M)⁻¹ * M := by
  apply chartMat_chartCoords I₀
  rw [colBlock_mul, Matrix.nonsing_inv_mul _ hM]

theorem normalizeCoords_mul_left {R : Type*} [CommRing R] {A : Matrix (Fin k) (Fin k) R}
    (hA : IsUnit A.det) (M : Matrix (Fin k) (Fin n) R) :
    normalizeCoords I₀ (A * M) = normalizeCoords I₀ M := by
  rw [normalizeCoords_def, normalizeCoords_def, colBlock_mul, Matrix.mul_inv_rev,
    Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]

@[simp]
theorem normalizeCoords_chartMat {R : Type*} [CommRing R]
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) :
    normalizeCoords I₀ (chartMat I₀ φ) = φ := by
  rw [normalizeCoords_def, colBlock_chartMat, inv_one, Matrix.one_mul, chartCoords_chartMat]

theorem normalizeCoords_map {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    {M : Matrix (Fin k) (Fin n) R} (hM : IsUnit (colBlock I₀ M).det) :
    normalizeCoords I₀ (M.map f) = f ∘ normalizeCoords I₀ M := by
  let g := algHomToCommRingHom f
  have hinv : (colBlock I₀ (M.map f))⁻¹ = (colBlock I₀ M)⁻¹.map f := by
    rw [colBlock_map]; exact map_inv_of_algHom f hM
  ext ⟨s, q⟩
  simp only [normalizeCoords_def, chartCoords_apply, Function.comp_apply, hinv]
  change ((colBlock I₀ M)⁻¹.map g * M.map g) s q.1 = g (((colBlock I₀ M)⁻¹ * M) s q.1)
  rw [← Matrix.map_mul, Matrix.map_apply]

/-- The `k × n` selector matrix `E_{I₀}` picking out rows indexed by `I₀`. -/
def selectorMat (R : Type*) [Zero R] [One R] : Matrix (Fin k) (Fin n) R :=
  Matrix.of fun s j ↦ if Set.powersetCard.ofFinEmbEquiv.symm I₀ s = j then 1 else 0

/-- Definitional formula for `selectorMat`. -/
theorem selectorMat_def (R : Type*) [Zero R] [One R] (s : Fin k) (j : Fin n) :
    selectorMat I₀ R s j = if Set.powersetCard.ofFinEmbEquiv.symm I₀ s = j then 1 else 0 := by
  rw [selectorMat, Matrix.of_apply]

@[simp]
theorem selectorMat_mul_apply {R : Type*} [Semiring R] (M : Matrix (Fin n) (Fin n) R)
    (s : Fin k) (j : Fin n) :
    (selectorMat I₀ R * M) s j = M (Set.powersetCard.ofFinEmbEquiv.symm I₀ s) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Set.powersetCard.ofFinEmbEquiv.symm I₀ s)]
  · simp [selectorMat_def]
  · intro t _ ht; simp [selectorMat_def, ht.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The explicit unipotent `n × n` section matrix `sectionMat I₀ φ` whose `I₀`-rows equal
`chartMat I₀ φ` and whose complementary rows equal the standard basis rows. -/
noncomputable def sectionMat {R : Type*} [Zero R] [One R]
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) : Matrix (Fin n) (Fin n) R := by
  classical
  exact Matrix.of fun i j ↦
    if hi : i ∈ (I₀ : Finset (Fin n)) then
      if hj : j ∉ (I₀ : Finset (Fin n)) then
        φ (((mem_iff_exists_chartIdxFin I₀ i).mp hi).choose, ⟨j, hj⟩)
      else if i = j then 1 else 0
    else if i = j then 1 else 0

@[simp]
theorem sectionMat_apply_ofFinEmbEquiv_symm {R : Type*} [Zero R] [One R]
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) (s : Fin k) (j : Fin n) :
    sectionMat I₀ φ (Set.powersetCard.ofFinEmbEquiv.symm I₀ s) j = chartMat I₀ φ s j := by
  classical
  have hmem : chartIdxFin I₀ s ∈ (I₀ : Finset (Fin n)) := chartIdxFin_mem I₀ s
  have hch : ((mem_iff_exists_chartIdxFin I₀ (chartIdxFin I₀ s)).mp hmem).choose = s :=
    chartIdxFin_injective I₀
      ((mem_iff_exists_chartIdxFin I₀ (chartIdxFin I₀ s)).mp hmem).choose_spec
  rw [sectionMat, Matrix.of_apply, chartMat_def]; simp only [hmem, ↓reduceDIte, hch]

theorem sectionMat_apply_notMem {R : Type*} [Zero R] [One R]
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) {i : Fin n}
    (hi : i ∉ (I₀ : Finset (Fin n))) (j : Fin n) :
    sectionMat I₀ φ i j = if i = j then 1 else 0 := by
  classical
  rw [sectionMat, Matrix.of_apply]; simp only [hi, ↓reduceDIte]

theorem sectionMat_apply_col_mem {R : Type*} [Zero R] [One R]
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) (i : Fin n) {j : Fin n}
    (hj : j ∈ (I₀ : Finset (Fin n))) :
    sectionMat I₀ φ i j = if i = j then 1 else 0 := by
  classical
  rw [sectionMat, Matrix.of_apply]; split_ifs <;> simp_all

@[simp]
theorem selectorMat_mul_sectionMat {R : Type*} [Semiring R]
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) :
    selectorMat I₀ R * sectionMat I₀ φ = chartMat I₀ φ := by
  ext s j; rw [selectorMat_mul_apply, sectionMat_apply_ofFinEmbEquiv_symm]

@[simp]
theorem sectionMat_map {R S : Type*} [Zero R] [One R] [Zero S] [One S]
    {F : Type*} [FunLike F R S] [ZeroHomClass F R S] [OneHomClass F R S] (f : F)
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) :
    (sectionMat I₀ φ).map f = sectionMat I₀ (f ∘ φ) := by
  classical
  ext i j
  by_cases hi : i ∈ (I₀ : Finset (Fin n))
  · obtain ⟨s, rfl⟩ := (mem_iff_exists_chartIdxFin I₀ i).mp hi
    rw [Matrix.map_apply, sectionMat_apply_ofFinEmbEquiv_symm,
      sectionMat_apply_ofFinEmbEquiv_symm]
    exact congrFun (congrFun (chartMat_map I₀ f φ) s) j
  · rw [Matrix.map_apply, sectionMat_apply_notMem I₀ φ hi, sectionMat_apply_notMem I₀ _ hi]
    split_ifs <;> simp

theorem sectionMat_map_algHom {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) :
    (sectionMat I₀ φ).map f = sectionMat I₀ (f ∘ φ) :=
  sectionMat_map I₀ (algHomToCommRingHom f) φ

/-- Matrix multiplication commutes with entrywise application of any `AlgHom` between commutative
rings, avoiding `Semiring` vs `CommRing` diamond checks on tensor products and localizations. -/
theorem matrix_map_mul_algHom {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    {l m p : Type*} [Fintype m] (A : Matrix l m R) (B : Matrix m p R) :
    (A * B).map f = A.map f * B.map f :=
  Matrix.map_mul (L := A) (M := B) (f := algHomToCommRingHom f)

/-- Transport `det(colBlock (chartMat φ * M⁻¹ᵀ))` along any `K`-algebra homomorphism `f`. -/
theorem map_det_colBlock_chartMat_mul_inv_transpose {K R S : Type*} [CommRing K] [CommRing R]
    [CommRing S] [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) {M : Matrix (Fin n) (Fin n) R}
    (hM : IsUnit M.det) :
    f (colBlock I₀ (chartMat I₀ φ * M⁻¹ᵀ)).det =
      (colBlock I₀ (chartMat I₀ (⇑f ∘ φ) * (M.map f)⁻¹ᵀ)).det := by
  rw [map_det_of_algHom f, ← colBlock_map, matrix_map_mul_algHom, chartMat_map_algHom,
    Matrix.transpose_map, ← map_inv_of_algHom f hM]

/-- Transport `det(colBlock (chartMat φ * Mᵀ))` along any `K`-algebra homomorphism `f`. -/
theorem map_det_colBlock_chartMat_mul_transpose {K R S : Type*} [CommRing K] [CommRing R]
    [CommRing S] [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) (M : Matrix (Fin n) (Fin n) R) :
    f (colBlock I₀ (chartMat I₀ φ * Mᵀ)).det =
      (colBlock I₀ (chartMat I₀ (⇑f ∘ φ) * (M.map f)ᵀ)).det := by
  rw [map_det_of_algHom f, ← colBlock_map, matrix_map_mul_algHom, chartMat_map_algHom,
    Matrix.transpose_map]

/-- Transport `normalizeCoords (chartMat φ * M⁻¹ᵀ)` along any `K`-algebra homomorphism `f`. -/
theorem map_normalizeCoords_mul_inv_transpose {K R S : Type*} [CommRing K] [CommRing R]
    [CommRing S] [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) {M : Matrix (Fin n) (Fin n) R}
    (hM : IsUnit M.det) (hcol : IsUnit (colBlock I₀ (chartMat I₀ φ * M⁻¹ᵀ)).det) :
    ⇑f ∘ normalizeCoords I₀ (chartMat I₀ φ * M⁻¹ᵀ) =
      normalizeCoords I₀ (chartMat I₀ (⇑f ∘ φ) * (M.map f)⁻¹ᵀ) := by
  have h1 := (normalizeCoords_map I₀ f hcol).symm
  rw [matrix_map_mul_algHom, chartMat_map_algHom, Matrix.transpose_map,
    ← map_inv_of_algHom f hM] at h1
  exact h1

/-- Transport `normalizeCoords (chartMat φ * Mᵀ)` along any `K`-algebra homomorphism `f`. -/
theorem map_normalizeCoords_mul_transpose {K R S : Type*} [CommRing K] [CommRing R]
    [CommRing S] [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) (M : Matrix (Fin n) (Fin n) R)
    (hcol : IsUnit (colBlock I₀ (chartMat I₀ φ * Mᵀ)).det) :
    ⇑f ∘ normalizeCoords I₀ (chartMat I₀ φ * Mᵀ) =
      normalizeCoords I₀ (chartMat I₀ (⇑f ∘ φ) * (M.map f)ᵀ) := by
  have h1 := (normalizeCoords_map I₀ f hcol).symm
  rw [matrix_map_mul_algHom, chartMat_map_algHom, Matrix.transpose_map] at h1
  exact h1

@[simp]
theorem sectionMat_zero {R : Type*} [Zero R] [One R] :
    sectionMat I₀ (0 : Module.Grassmannian.PluckerChartIdx I₀ → R) = 1 := by
  classical
  ext i j
  rw [Matrix.one_apply]
  by_cases hi : i ∈ (I₀ : Finset (Fin n))
  · obtain ⟨s, rfl⟩ := (mem_iff_exists_chartIdxFin I₀ i).mp hi
    rw [sectionMat_apply_ofFinEmbEquiv_symm, chartMat_def]
    by_cases hj : j ∉ (I₀ : Finset (Fin n))
    · have hne : chartIdxFin I₀ s ≠ j := fun h ↦ hj (h ▸ chartIdxFin_mem I₀ s)
      simp [hj, hne]
    · simp [hj]
  · exact sectionMat_apply_notMem I₀ _ hi j

/-- Multiplication law for unipotent sections:
`sectionMat I₀ φ * sectionMat I₀ ψ = sectionMat I₀ (φ + ψ)`. -/
theorem sectionMat_mul_sectionMat {R : Type*} [Semiring R]
    (φ ψ : Module.Grassmannian.PluckerChartIdx I₀ → R) :
    sectionMat I₀ φ * sectionMat I₀ ψ = sectionMat I₀ (φ + ψ) := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ (I₀ : Finset (Fin n))
  · obtain ⟨s, rfl⟩ := (mem_iff_exists_chartIdxFin I₀ i).mp hi
    rw [sectionMat_apply_ofFinEmbEquiv_symm]
    by_cases hj : j ∈ (I₀ : Finset (Fin n))
    · obtain ⟨t, rfl⟩ := (mem_iff_exists_chartIdxFin I₀ j).mp hj
      rw [chartMat_apply_ofFinEmbEquiv_symm, Finset.sum_eq_single (chartIdxFin I₀ t)]
      · simp
      · intro r _ hrt
        rw [sectionMat_apply_col_mem I₀ ψ r hj, ite_eq_right (fun h ↦ hrt h), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [chartMat_apply_notMem I₀ _ s ⟨j, hj⟩, Pi.add_apply]
      have hsub : ∀ r : Fin n, sectionMat I₀ φ (chartIdxFin I₀ s) r * sectionMat I₀ ψ r j =
          if r = chartIdxFin I₀ s then sectionMat I₀ ψ (chartIdxFin I₀ s) j
          else if r = j then sectionMat I₀ φ (chartIdxFin I₀ s) j else 0 := by
        intro r
        by_cases hrs : r = chartIdxFin I₀ s
        · subst hrs; simp
        · rw [ite_eq_right (fun h ↦ hrs h)]
          by_cases hrj : r = j
          · subst hrj; simp [sectionMat_apply_notMem I₀ ψ hj]
          · rw [ite_eq_right (fun h ↦ hrj h)]
            by_cases hr : r ∈ (I₀ : Finset (Fin n))
            · obtain ⟨t, rfl⟩ := (mem_iff_exists_chartIdxFin I₀ r).mp hr
              have hst : s ≠ t := fun h ↦ hrs (congrArg (chartIdxFin I₀) h.symm)
              simp [hst]
            · simp [sectionMat_apply_notMem I₀ ψ hr, hrj]
      have hne : chartIdxFin I₀ s ≠ j := fun h ↦ hj (h ▸ hi)
      simp_rw [hsub]
      rw [Finset.sum_eq_add (chartIdxFin I₀ s) j hne]
      · simp [hne.symm, add_comm, chartMat_apply_notMem I₀ _ s ⟨j, hj⟩]
      · rintro r _ ⟨hr1, hr2⟩; simp [hr1, hr2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
  · rw [sectionMat_apply_notMem I₀ _ hi, Finset.sum_eq_single i]
    · simp [sectionMat_apply_notMem I₀ φ hi, sectionMat_apply_notMem I₀ ψ hi]
    · intro r _ hri; simp [sectionMat_apply_notMem I₀ φ hi, hri.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

@[simp]
theorem sectionMat_mul_neg {R : Type*} [Ring R]
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) :
    sectionMat I₀ φ * sectionMat I₀ (-φ) = 1 := by
  rw [sectionMat_mul_sectionMat, add_neg_cancel, sectionMat_zero]

@[simp]
theorem sectionMat_neg_mul {R : Type*} [Ring R]
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) :
    sectionMat I₀ (-φ) * sectionMat I₀ φ = 1 := by
  rw [sectionMat_mul_sectionMat, neg_add_cancel, sectionMat_zero]

@[simp]
theorem det_sectionMat {R : Type*} [CommRing R]
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R) :
    (sectionMat I₀ φ).det = 1 := by
  classical
  have hzero : ∀ i, i ∉ (I₀ : Finset (Fin n)) → ∀ j, j ∈ (I₀ : Finset (Fin n)) →
      sectionMat I₀ φ i j = 0 := by
    intro i hi j hj
    have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [sectionMat_apply_notMem I₀ φ hi, hne]
  rw [Matrix.twoBlockTriangular_det (sectionMat I₀ φ) (fun i ↦ i ∈ (I₀ : Finset (Fin n))) hzero]
  have h1 : (sectionMat I₀ φ).toSquareBlockProp (fun i ↦ i ∈ (I₀ : Finset (Fin n))) = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, sectionMat_apply_col_mem I₀ φ i hj,
      Matrix.one_apply]
    simp
  have h2 : (sectionMat I₀ φ).toSquareBlockProp (fun i ↦ ¬(i ∈ (I₀ : Finset (Fin n)))) = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, sectionMat_apply_notMem I₀ φ hi,
      Matrix.one_apply]
    simp
  rw [h1, h2]; simp only [Matrix.det_one, mul_one]

/-- A matrix `h : Matrix (Fin n) (Fin n) R` lies in the parabolic subgroup `P_{I₀}` if its
`(I₀, I₀ᶜ)` block vanishes, i.e. `h i j = 0` whenever `i ∈ I₀` and `j ∉ I₀`. -/
def IsParabolic {R : Type*} [Zero R] (h : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, i ∈ (I₀ : Finset (Fin n)) → j ∉ (I₀ : Finset (Fin n)) → h i j = 0

/-- Unfolding characterization of `IsParabolic`. -/
theorem isParabolic_iff {R : Type*} [Zero R] {h : Matrix (Fin n) (Fin n) R} :
    IsParabolic I₀ h ↔
      ∀ i j : Fin n, i ∈ (I₀ : Finset (Fin n)) → j ∉ (I₀ : Finset (Fin n)) → h i j = 0 :=
  Iff.rfl

/-- Mapping a parabolic matrix entrywise along a `K`-algebra homomorphism preserves
`IsParabolic`. -/
theorem isParabolic_map_algHom {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    {h : Matrix (Fin n) (Fin n) R} (hh : IsParabolic I₀ h) :
    IsParabolic I₀ (h.map f) := by
  rw [isParabolic_iff] at hh ⊢
  intro i j hi hj
  rw [Matrix.map_apply, hh i j hi hj, map_zero]

/-- The `(I₀, I₀)` square block of `h : Matrix (Fin n) (Fin n) R`, indexed by `Fin k × Fin k`. -/
def parabolicTopBlock {R : Type*} (h : Matrix (Fin n) (Fin n) R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun s t ↦ h (Set.powersetCard.ofFinEmbEquiv.symm I₀ s)
    (Set.powersetCard.ofFinEmbEquiv.symm I₀ t)

@[simp]
theorem parabolicTopBlock_apply {R : Type*} (h : Matrix (Fin n) (Fin n) R) (s t : Fin k) :
    parabolicTopBlock I₀ h s t =
      h (Set.powersetCard.ofFinEmbEquiv.symm I₀ s)
        (Set.powersetCard.ofFinEmbEquiv.symm I₀ t) := by
  rw [parabolicTopBlock, Matrix.of_apply]

@[simp]
theorem parabolicTopBlock_map {R S : Type*} (f : R → S) (h : Matrix (Fin n) (Fin n) R) :
    parabolicTopBlock I₀ (h.map f) = (parabolicTopBlock I₀ h).map f := by
  ext s t; simp

/-- If `h` is parabolic for `I₀`, then `E_{I₀} * h = parabolicTopBlock I₀ h * E_{I₀}`. -/
theorem selectorMat_mul_of_isParabolic {R : Type*} [Semiring R] {h : Matrix (Fin n) (Fin n) R}
    (hh : IsParabolic I₀ h) :
    selectorMat I₀ R * h = parabolicTopBlock I₀ h * selectorMat I₀ R := by
  classical
  ext s j
  rw [selectorMat_mul_apply, Matrix.mul_apply]
  by_cases hj : j ∈ (I₀ : Finset (Fin n))
  · obtain ⟨t, rfl⟩ := (mem_iff_exists_chartIdxFin I₀ j).mp hj
    rw [Finset.sum_eq_single t]
    · simp [selectorMat_def]
    · intro r _ hrt; simp [selectorMat_def, (chartIdxFin_injective I₀).eq_iff, hrt]
    · intro ht; exact absurd (Finset.mem_univ _) ht
  · rw [hh (chartIdxFin I₀ s) j (chartIdxFin_mem I₀ s) hj]
    symm
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : chartIdxFin I₀ r ≠ j := fun h' ↦ hj (h' ▸ chartIdxFin_mem I₀ r)
    simp [selectorMat_def, hne]

/-- Determinant factorization for parabolic matrices: `h.det` equals the product of the determinants
of its `I₀`-block and `I₀ᶜ`-block. -/
theorem det_of_isParabolic {R : Type*} [CommRing R] {h : Matrix (Fin n) (Fin n) R}
    (hh : IsParabolic I₀ h) :
    h.det = (parabolicTopBlock I₀ h).det *
      (h.toSquareBlockProp (fun i ↦ i ∉ (I₀ : Finset (Fin n)))).det := by
  classical
  rw [Matrix.twoBlockTriangular_det' h (fun i ↦ i ∈ (I₀ : Finset (Fin n)))
    (fun i hi j hj ↦ hh i j hi hj)]
  congr 1
  let e : Fin k ≃ {i : Fin n // i ∈ (I₀ : Finset (Fin n))} :=
    { toFun := fun s ↦ ⟨chartIdxFin I₀ s, chartIdxFin_mem I₀ s⟩
      invFun := fun i ↦ ((mem_iff_exists_chartIdxFin I₀ i.1).mp i.2).choose
      left_inv := fun s ↦ chartIdxFin_injective I₀
        ((mem_iff_exists_chartIdxFin I₀ (chartIdxFin I₀ s)).mp (chartIdxFin_mem I₀ s)).choose_spec
      right_inv := fun i ↦
        Subtype.ext ((mem_iff_exists_chartIdxFin I₀ i.1).mp i.2).choose_spec }
  have hmat : parabolicTopBlock I₀ h =
      (h.toSquareBlockProp (fun i ↦ i ∈ (I₀ : Finset (Fin n)))).submatrix e e := by
    ext s t; rfl
  rw [hmat, Matrix.det_submatrix_equiv_self]; congr! 1

end ChartAndSection

/-! ### Parabolic subgroup and big-cell coordinate rings -/

section CoordinateRings

variable (K : Type u) [CommRing K] {k n : ℕ} (I₀ : Set.powersetCard (Fin n) k)

/-- Index type for entries of matrices in the parabolic subgroup `P_{I₀}`. -/
abbrev ParabolicIdx : Type :=
  {p : Fin n × Fin n // ¬(p.1 ∈ (I₀ : Finset (Fin n)) ∧ p.2 ∉ (I₀ : Finset (Fin n)))}

/-- Generic polynomial parabolic matrix over `MvPolynomial (ParabolicIdx I₀) K`. -/
noncomputable def polyParabolic :
    Matrix (Fin n) (Fin n) (MvPolynomial (ParabolicIdx I₀) K) := by
  classical
  exact Matrix.of fun i j ↦
    if h : ¬(i ∈ (I₀ : Finset (Fin n)) ∧ j ∉ (I₀ : Finset (Fin n))) then
      MvPolynomial.X ⟨(i, j), h⟩
    else 0

theorem polyParabolic_apply_of_mem {i j : Fin n}
    (h : ¬(i ∈ (I₀ : Finset (Fin n)) ∧ j ∉ (I₀ : Finset (Fin n)))) :
    polyParabolic K I₀ i j = MvPolynomial.X ⟨(i, j), h⟩ := by
  classical
  rw [polyParabolic, Matrix.of_apply, dite_eq_left h]

theorem isParabolic_polyParabolic : IsParabolic I₀ (polyParabolic K I₀) := by
  classical
  intro i j hi hj
  rw [polyParabolic, Matrix.of_apply, dite_eq_right (not_not.mpr ⟨hi, hj⟩)]

/-- The determinant of the generic parabolic matrix `polyParabolic K I₀`. -/
noncomputable def parabolicDet : MvPolynomial (ParabolicIdx I₀) K :=
  (polyParabolic K I₀).det

/-- The coordinate ring of the parabolic group `P_{I₀}` over `K`. -/
abbrev ParabolicRing : Type u :=
  Localization.Away (parabolicDet K I₀)

instance isStandardSmooth_parabolicRing : Algebra.IsStandardSmooth K (ParabolicRing K I₀) := by
  have : Algebra.IsStandardSmooth (MvPolynomial (ParabolicIdx I₀) K) (ParabolicRing K I₀) :=
    Algebra.IsStandardSmooth.localization_away (parabolicDet K I₀)
  exact Algebra.IsStandardSmooth.trans K (MvPolynomial (ParabolicIdx I₀) K) (ParabolicRing K I₀)

/-- The universal invertible parabolic matrix over `ParabolicRing K I₀`. -/
noncomputable def univParabolic : Matrix (Fin n) (Fin n) (ParabolicRing K I₀) :=
  (polyParabolic K I₀).map (algebraMap (MvPolynomial (ParabolicIdx I₀) K) (ParabolicRing K I₀))

theorem isParabolic_univParabolic : IsParabolic I₀ (univParabolic K I₀) := by
  intro i j hi hj
  rw [univParabolic, Matrix.map_apply, isParabolic_polyParabolic K I₀ i j hi hj, map_zero]

theorem isUnit_det_univParabolic : IsUnit (univParabolic K I₀).det := by
  rw [univParabolic, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit (parabolicDet K I₀)

theorem isUnit_det_parabolicTopBlock_univParabolic :
    IsUnit (parabolicTopBlock I₀ (univParabolic K I₀)).det := by
  have h := isUnit_det_univParabolic K I₀
  rw [det_of_isParabolic I₀ (isParabolic_univParabolic K I₀)] at h
  exact isUnit_of_mul_isUnit_left h

/-- Construct a `K`-algebra homomorphism `ParabolicRing K I₀ →ₐ[K] R` from any invertible
parabolic matrix `h : Matrix (Fin n) (Fin n) R`. -/
noncomputable def parabolicEval {R : Type*} [CommRing R] [Algebra K R]
    {h : Matrix (Fin n) (Fin n) R} (hh : IsParabolic I₀ h) (hdet : IsUnit h.det) :
    ParabolicRing K I₀ →ₐ[K] R :=
  IsLocalization.Away.liftAlgHom (parabolicDet K I₀)
    (f := MvPolynomial.aeval fun p : ParabolicIdx I₀ ↦ h p.1.1 p.1.2)
    (by
      have hmap : (polyParabolic K I₀).map
          (MvPolynomial.aeval (R := K) fun p : ParabolicIdx I₀ ↦ h p.1.1 p.1.2) = h := by
        classical
        ext i j
        by_cases hij : ¬(i ∈ (I₀ : Finset (Fin n)) ∧ j ∉ (I₀ : Finset (Fin n)))
        · rw [Matrix.map_apply, polyParabolic_apply_of_mem K I₀ hij, MvPolynomial.aeval_X]
        · push Not at hij
          rw [Matrix.map_apply, isParabolic_polyParabolic K I₀ i j hij.1 hij.2, map_zero,
            hh i j hij.1 hij.2]
      rw [parabolicDet, map_det_of_algHom, hmap]; exact hdet)

@[simp]
theorem univParabolic_map_parabolicEval {R : Type*} [CommRing R] [Algebra K R]
    {h : Matrix (Fin n) (Fin n) R} (hh : IsParabolic I₀ h) (hdet : IsUnit h.det) :
    (univParabolic K I₀).map (parabolicEval K I₀ hh hdet) = h := by
  classical
  ext i j
  by_cases hij : ¬(i ∈ (I₀ : Finset (Fin n)) ∧ j ∉ (I₀ : Finset (Fin n)))
  · simp [univParabolic, polyParabolic_apply_of_mem K I₀ hij, parabolicEval,
      IsLocalization.Away.lift_eq]
  · push Not at hij
    rw [Matrix.map_apply, isParabolic_univParabolic K I₀ i j hij.1 hij.2, map_zero,
      hh i j hij.1 hij.2]

theorem parabolicRing_algHom_ext {R : Type*} [CommRing R] [Algebra K R]
    {f g : ParabolicRing K I₀ →ₐ[K] R}
    (h : (univParabolic K I₀).map f = (univParabolic K I₀).map g) : f = g := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (parabolicDet K I₀))
  have hcomp : f.comp (IsScalarTower.toAlgHom K (MvPolynomial (ParabolicIdx I₀) K)
      (ParabolicRing K I₀)) =
      g.comp (IsScalarTower.toAlgHom K (MvPolynomial (ParabolicIdx I₀) K)
        (ParabolicRing K I₀)) := by
    apply MvPolynomial.algHom_ext; intro p
    have hp := congrFun (congrFun h p.1.1) p.1.2
    simpa [univParabolic, polyParabolic_apply_of_mem K I₀ p.2] using hp
  exact congrArg AlgHom.toRingHom hcomp

/-- Strictly lower-triangular index type for `U⁻`. -/
abbrev LowerUnipIdx (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.2 < p.1}

/-- Upper-triangular index type for `B`. -/
abbrev UpperTriIdx (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 ≤ p.2}

/-- The product of the diagonal indeterminates of `B` in `K[U⁻ × B]`. -/
noncomputable def bigCellDiagProd (n : ℕ) :
    MvPolynomial (LowerUnipIdx n ⊕ UpperTriIdx n) K :=
  ∏ i : Fin n, MvPolynomial.X (Sum.inr ⟨(i, i), le_rfl⟩)

/-- The coordinate ring of the big cell `U⁻ × B` over `K`. -/
abbrev BigCellRing (n : ℕ) : Type u :=
  Localization.Away (bigCellDiagProd K n)

instance isStandardSmooth_bigCellRing (n : ℕ) : Algebra.IsStandardSmooth K (BigCellRing K n) := by
  have : Algebra.IsStandardSmooth (MvPolynomial (LowerUnipIdx n ⊕ UpperTriIdx n) K)
      (BigCellRing K n) :=
    Algebra.IsStandardSmooth.localization_away (bigCellDiagProd K n)
  exact Algebra.IsStandardSmooth.trans K (MvPolynomial (LowerUnipIdx n ⊕ UpperTriIdx n) K)
    (BigCellRing K n)

/-- Universal lower unitriangular matrix `u⁻` over `BigCellRing K n`. -/
noncomputable def univLower (n : ℕ) : Matrix (Fin n) (Fin n) (BigCellRing K n) :=
  Matrix.of fun i j ↦
    if h : j < i then
      algebraMap (MvPolynomial (LowerUnipIdx n ⊕ UpperTriIdx n) K) (BigCellRing K n)
        (MvPolynomial.X (Sum.inl ⟨(i, j), h⟩))
    else if i = j then 1 else 0

/-- Universal invertible upper-triangular matrix `b` over `BigCellRing K n`. -/
noncomputable def univUpper (n : ℕ) : Matrix (Fin n) (Fin n) (BigCellRing K n) :=
  Matrix.of fun i j ↦
    if h : i ≤ j then
      algebraMap (MvPolynomial (LowerUnipIdx n ⊕ UpperTriIdx n) K) (BigCellRing K n)
        (MvPolynomial.X (Sum.inr ⟨(i, j), h⟩))
    else 0

/-- The universal big-cell product matrix `g = u⁻ * b` over `BigCellRing K n`. -/
noncomputable def univBigCell (n : ℕ) : Matrix (Fin n) (Fin n) (BigCellRing K n) :=
  univLower K n * univUpper K n

/-- Definitional formula for `univBigCell K n`. -/
theorem univBigCell_def (n : ℕ) :
    univBigCell K n = univLower K n * univUpper K n := by
  rw [univBigCell]

theorem blockUnitriangular_univLower (n : ℕ) :
    (univLower K n).BlockUnitriangular (toDual ∘ (id : Fin n → Fin n)) := by
  rw [Matrix.blockUnitriangular_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · have hij' : i < j := toDual_lt_toDual.mp hij
    simp [univLower, not_lt_of_gt hij', hij'.ne]
  · have hij' : i = j := toDual_inj.mp hij
    subst hij'; simp [univLower]

theorem blockTriangular_univUpper (n : ℕ) :
    (univUpper K n).BlockTriangular (id : Fin n → Fin n) := by
  intro i j hij
  have hnot : ¬(i ≤ j) := not_le.mpr hij
  rw [univUpper, Matrix.of_apply, dite_eq_right hnot]

theorem det_univUpper (n : ℕ) :
    (univUpper K n).det =
      algebraMap (MvPolynomial (LowerUnipIdx n ⊕ UpperTriIdx n) K) (BigCellRing K n)
        (bigCellDiagProd K n) := by
  rw [Matrix.det_of_isUpperTriangular (blockTriangular_univUpper K n)]
  simp only [bigCellDiagProd, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [univUpper]

theorem isUnit_det_univUpper (n : ℕ) : IsUnit (univUpper K n).det := by
  rw [det_univUpper]; exact IsLocalization.Away.algebraMap_isUnit (bigCellDiagProd K n)

theorem isUnit_det_univLower (n : ℕ) : IsUnit (univLower K n).det :=
  (blockUnitriangular_univLower K n).isUnit_det

theorem isUnit_leadingBlockMinorProduct_univBigCell (n : ℕ) :
    IsUnit (Matrix.leadingBlockMinorProduct (id : Fin n → Fin n) (univBigCell K n)) := by
  rw [Matrix.isUnit_leadingBlockMinorProduct_iff]
  intro i
  have h1 : (univBigCell K n).toSquareBlockProp (fun j ↦ id j ≤ id i) =
      (univLower K n).toSquareBlockProp (fun j ↦ id j ≤ id i) *
        (univUpper K n).toSquareBlockProp (fun j ↦ id j ≤ id i) := by
    rw [univBigCell]
    exact (blockTriangular_univUpper K n).toSquareBlockProp_mul
      (fun _ _ h₁ h₂ ↦ h₁.trans h₂) (univLower K n)
  rw [h1, Matrix.det_mul]
  exact (((blockUnitriangular_univLower K n).toSquareBlockProp _).isUnit_det).mul
    ((blockTriangular_univUpper K n).isUnit_det_toSquareBlockProp (isUnit_det_univUpper K n)
      (fun _ _ h₁ h₂ ↦ h₁.trans h₂))

/-- Construct a `K`-algebra homomorphism `BigCellRing K n →ₐ[K] R` from a lower unitriangular
matrix `u` and an invertible upper-triangular matrix `b` over `R`. -/
noncomputable def bigCellEval {R : Type*} [CommRing R] [Algebra K R] {n : ℕ}
    {u b : Matrix (Fin n) (Fin n) R}
    (hb : b.BlockTriangular (id : Fin n → Fin n)) (hbdet : IsUnit b.det) :
    BigCellRing K n →ₐ[K] R :=
  IsLocalization.Away.liftAlgHom (bigCellDiagProd K n)
    (f := MvPolynomial.aeval (Sum.elim (fun p : LowerUnipIdx n ↦ u p.1.1 p.1.2)
      (fun p : UpperTriIdx n ↦ b p.1.1 p.1.2)))
    (by
      rw [bigCellDiagProd, map_prod]
      have hdet : b.det = ∏ i : Fin n, b i i := Matrix.det_of_isUpperTriangular hb
      rw [hdet] at hbdet
      convert hbdet using 1
      refine Finset.prod_congr rfl fun i _ ↦ by simp)

@[simp]
theorem univLower_map_bigCellEval {R : Type*} [CommRing R] [Algebra K R] {n : ℕ}
    {u b : Matrix (Fin n) (Fin n) R}
    (hu : u.BlockUnitriangular (toDual : Fin n → (Fin n)ᵒᵈ))
    (hb : b.BlockTriangular (id : Fin n → Fin n)) (hbdet : IsUnit b.det) :
    (univLower K n).map (bigCellEval K (u := u) hb hbdet) = u := by
  ext i j
  rw [Matrix.map_apply, univLower, Matrix.of_apply]
  split_ifs with h1 h2
  · simp [bigCellEval, IsLocalization.Away.lift_eq]
  · subst h2; rw [map_one, hu.apply_of_eq rfl, Matrix.one_apply_eq]
  · rw [map_zero]
    exact (hu.blockTriangular (toDual_lt_toDual.mpr (lt_of_le_of_ne (not_lt.mp h1) h2))).symm

@[simp]
theorem univUpper_map_bigCellEval {R : Type*} [CommRing R] [Algebra K R] {n : ℕ}
    {u b : Matrix (Fin n) (Fin n) R}
    (hb : b.BlockTriangular (id : Fin n → Fin n)) (hbdet : IsUnit b.det) :
    (univUpper K n).map (bigCellEval K (u := u) hb hbdet) = b := by
  ext i j
  rw [Matrix.map_apply, univUpper, Matrix.of_apply]
  split_ifs with h1
  · simp [bigCellEval, IsLocalization.Away.lift_eq]
  · rw [map_zero]; exact (hb (not_le.mp h1)).symm

theorem bigCellRing_algHom_ext {R : Type*} [CommRing R] [Algebra K R] {n : ℕ}
    {f g : BigCellRing K n →ₐ[K] R}
    (hL : (univLower K n).map f = (univLower K n).map g)
    (hU : (univUpper K n).map f = (univUpper K n).map g) : f = g := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (bigCellDiagProd K n))
  have hcomp : f.comp (IsScalarTower.toAlgHom K (MvPolynomial (LowerUnipIdx n ⊕ UpperTriIdx n) K)
      (BigCellRing K n)) =
      g.comp (IsScalarTower.toAlgHom K (MvPolynomial (LowerUnipIdx n ⊕ UpperTriIdx n) K)
        (BigCellRing K n)) := by
    apply MvPolynomial.algHom_ext
    rintro (p | p)
    · simpa [univLower, p.2] using congrFun (congrFun hL p.1.1) p.1.2
    · simpa [univUpper, p.2] using congrFun (congrFun hU p.1.1) p.1.2
  exact congrArg AlgHom.toRingHom hcomp

end CoordinateRings

/-! ### Upper- and lower-triangular chart invariance predicates -/

section Invariance

variable {K : Type u} [CommRing K] {k n : ℕ} {I₀ : Set.powersetCard (Fin n) k}

/-- An ideal `J` in the Grassmannian chart ring `MvPolynomial (PluckerChartIdx I₀) K` is
upper-triangular (`B`) invariant if for every `K`-algebra `R`, every `R`-point `φ` of `V(J)`,
and every invertible upper-triangular matrix `b` over `R` keeping `chartMat I₀ φ * bᵀ` in the
`I₀`-chart, the normalized transformed point also lies in `V(J)`. -/
def IsUpperTriInvariant (J : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra K R]
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R)
    (b : Matrix (Fin n) (Fin n) R),
    J ≤ RingHom.ker (MvPolynomial.aeval φ).toRingHom →
    b.BlockTriangular (id : Fin n → Fin n) →
    IsUnit b.det →
    IsUnit (colBlock I₀ (chartMat I₀ φ * bᵀ)).det →
    J ≤ RingHom.ker (MvPolynomial.aeval (normalizeCoords I₀ (chartMat I₀ φ * bᵀ))).toRingHom

/-- Unfolding characterization of `IsUpperTriInvariant`. -/
theorem isUpperTriInvariant_iff
    {J : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)} :
    IsUpperTriInvariant J ↔
      ∀ (R : Type u) [CommRing R] [Algebra K R]
        (φ : Module.Grassmannian.PluckerChartIdx I₀ → R)
        (b : Matrix (Fin n) (Fin n) R),
        J ≤ RingHom.ker (MvPolynomial.aeval φ).toRingHom →
        b.BlockTriangular (id : Fin n → Fin n) →
        IsUnit b.det →
        IsUnit (colBlock I₀ (chartMat I₀ φ * bᵀ)).det →
        J ≤ RingHom.ker (MvPolynomial.aeval (normalizeCoords I₀ (chartMat I₀ φ * bᵀ))).toRingHom :=
  Iff.rfl

/-- An ideal `J` in the Grassmannian chart ring `MvPolynomial (PluckerChartIdx I₀) K` is
lower-triangular (`B⁻`) invariant if for every `K`-algebra `R`, every `R`-point `φ` of `V(J)`,
and every invertible lower-triangular matrix `l` over `R` keeping `chartMat I₀ φ * lᵀ` in the
`I₀`-chart, the normalized transformed point also lies in `V(J)`. -/
def IsLowerTriInvariant (J : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)) :
    Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra K R]
    (φ : Module.Grassmannian.PluckerChartIdx I₀ → R)
    (l : Matrix (Fin n) (Fin n) R),
    J ≤ RingHom.ker (MvPolynomial.aeval φ).toRingHom →
    l.BlockTriangular (toDual ∘ (id : Fin n → Fin n)) →
    IsUnit l.det →
    IsUnit (colBlock I₀ (chartMat I₀ φ * lᵀ)).det →
    J ≤ RingHom.ker (MvPolynomial.aeval (normalizeCoords I₀ (chartMat I₀ φ * lᵀ))).toRingHom

/-- Unfolding characterization of `IsLowerTriInvariant`. -/
theorem isLowerTriInvariant_iff
    {J : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)} :
    IsLowerTriInvariant J ↔
      ∀ (R : Type u) [CommRing R] [Algebra K R]
        (φ : Module.Grassmannian.PluckerChartIdx I₀ → R)
        (l : Matrix (Fin n) (Fin n) R),
        J ≤ RingHom.ker (MvPolynomial.aeval φ).toRingHom →
        l.BlockTriangular (toDual ∘ (id : Fin n → Fin n)) →
        IsUnit l.det →
        IsUnit (colBlock I₀ (chartMat I₀ φ * lᵀ)).det →
        J ≤ RingHom.ker (MvPolynomial.aeval (normalizeCoords I₀ (chartMat I₀ φ * lᵀ))).toRingHom :=
  Iff.rfl

end Invariance

end Papers.arxiv_2112_08036

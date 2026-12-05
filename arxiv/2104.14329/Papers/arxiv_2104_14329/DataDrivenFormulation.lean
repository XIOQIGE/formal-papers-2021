module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Esteban G. Tabak, Giulio Trigila, and Wenjun Zhao, "Distributional barycenter problem through
data-driven flows", arXiv:2104.14329 (v1), https://arxiv.org/abs/2104.14329. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import TauCeti.Data.Matrix.Scaling.Basic

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Data-Driven Conditional Density Estimators and Test-Functional Positivity

This module formalizes Section 4 of Esteban G. Tabak, Giulio Trigila, and Wenjun Zhao,
*Distributional barycenter problem through data-driven flows* (`arXiv:2104.14329v1`).

We construct and analyze the sample-based conditional kernel density estimators, empirical
centering matrices, symmetric Sinkhorn bistochastic kernel factorizations, categorical factor
matrices, data-driven test functionals, two-point conditional costs, and quadratic-form and
trace positivity theorems underlying the data-driven distributional barycenter problems.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2104_14329`:

- **Nadaraya-Watson CKDE and empirical centering matrix**:
  - `nadarayaWatsonMatrix`, `nadarayaWatsonMatrix_def`,
    `nadarayaWatsonMatrix_apply`: row-normalized kernel weight matrix `Z_{ik}` in `z`-space.
  - `nadarayaWatsonMatrix_nonneg`, `nadarayaWatsonMatrix_pos`,
    `sum_col_nadarayaWatsonMatrix`, `sum_col_nadarayaWatsonMatrix_of_pos`:
    entrywise nonnegativity/positivity and column-stochastic normalization `∑ i, Z i k = 1`.
  - `ckdeEstimate`, `ckdeEstimate_def`: conditional kernel density estimate
    `∑ i, Ka y₀ (y i) * Z i k`.
  - `centeringMatrix`, `centeringMatrix_def`, `centeringMatrix_apply`:
    empirical centering matrix `C_{il} = Z_{il} - (1 / N) ∑_k Z_{ik}` along `z`-columns.
  - `sum_row_centeringMatrix`, `centeringMatrix_apply_of_sum_row_eq_one`,
    `ckdeEstimate_sub_mean_eq_sum_centeringMatrix`: row-sum vanishing, simplification on
    row-normalized `Z`, and the empirical centering identity for
    `ρ_T(y_l | z_l) - E_z ρ_T(y_l | z)`.
- **Symmetric Sinkhorn bistochastic factorization and categorical factor matrix**:
  - `isDiagonalScaling_iff_eq_diagonal_mul_diagonal`: matrix product equivalence
    `IsDiagonalScaling Z K u v ↔ Z = diagonal u * K * diagonal v`.
  - `posSemidef_of_isDiagonalScaling`, `posDef_of_isDiagonalScaling`:
    transfer of positive semidefiniteness and positive definiteness under symmetric positive
    diagonal scaling `Z = D K D`.
  - `existsUnique_symmetric_sinkhorn_bistochastic`: existence and uniqueness of a
    bistochastic matrix `Z` obtained from a symmetric strictly positive kernel `K` via symmetric
    positive diagonal scaling `Z = D K D`, together with symmetry, strict positivity, and
    preservation of positive semidefiniteness and positive definiteness.
  - `symmSinkhornMatrix`, `symmSinkhornDiag`, and companion specification lemmas
    `symmSinkhornMatrix_isDiagonalScaling`, `symmSinkhornMatrix_eq_mul`,
    `symmSinkhornMatrix_hasMarginals`, `symmSinkhornMatrix_transpose`,
    `symmSinkhornMatrix_pos`, `symmSinkhornMatrix_nonneg`,
    `symmSinkhornMatrix_posSemidef`, `symmSinkhornMatrix_posDef`, and
    `eq_symmSinkhornMatrix_of_bistochastic`.
  - `categoricalMatrix`, `categoricalMatrix_def`, `categoricalMatrix_apply`:
    within-class uniform bistochastic matrix `Z_{ij} = 1 / |{k | z_k = z_i}|` for `z_i = z_j`.
  - `categoricalMatrix_transpose`, `categoricalMatrix_isSymm`,
    `categoricalMatrix_nonneg`, `categoricalMatrix_hasMarginals`,
    `categoricalMatrix_mul_self`, `categoricalMatrix_posSemidef`:
    symmetry, nonnegativity, bistochasticity, idempotence `Z * Z = Z`, and positive
    semidefiniteness.
- **Data-driven test functionals and two-point conditional cost**:
  - `dataDrivenTestKernel`, `dataDrivenTestKernel_eq_trace`: kernel test component
    `∑ i, ∑ l, Ka l i * C i l = (Ka * C).trace`.
  - `dataDrivenTestFeature`, `dataDrivenTestFeature_eq_dotProduct`: scalar feature
    test component `∑ i, ∑ k, f i * f k * C k i = f ⬝ᵥ (C *ᵥ f)`.
  - `dataDrivenTestVecFeature`, `sum_factorized_centered_eq_dataDrivenTestFeature`:
    vectorial feature test component and exact algebraic derivation from factorized test functions
    `F(y_i, z_j) = λ f(y_i) g(z_j)` with `g(z_k) = ∑ m, f(y_m) Z_{mk}`.
  - `dataDrivenTwoPointCost`: sample-based two-point conditional cost weighted by `Z`.
- **Positivity of `L_F` (Proposition 4) and equality characterizations**:
  - `dotProduct_centeringMatrix_mulVec_eq`: exact centered quadratic-form identity
    `x ⬝ᵥ (C *ᵥ x) = (x - x̄) ⬝ᵥ (Z *ᵥ (x - x̄))` whenever `∀ k, ∑ i, Z i k = 1`.
  - `centeringMatrix_quadForm_nonneg_of_quadForm_nonneg`,
    `centeringMatrix_quadForm_nonneg`, `centeringMatrix_isSymm`,
    `centeringMatrix_posSemidef`: quadratic-form nonnegativity (without assuming `C` is
    symmetric) and positive semidefiniteness when `Z` is symmetric and column-normalized.
  - `trace_mul_nonneg_of_posSemidef_of_quadForm_nonneg`: nonnegativity of `(A * C).trace`
    for positive semidefinite `A` and any (possibly asymmetric) matrix `C` with nonnegative
    quadratic form `∀ x, 0 ≤ x ⬝ᵥ (C *ᵥ x)`.
  - `dataDrivenTestFeature_nonneg`, `dataDrivenTestVecFeature_nonneg`,
    `dataDrivenTestKernel_nonneg`, `dataDrivenTest_nonneg_symmSinkhornMatrix`,
    `dataDrivenTest_nonneg_categoricalMatrix`: nonnegativity of both data-driven test
    functionals in general and specialized to symmetric Sinkhorn and categorical estimators.
  - `dataDrivenTestFeature_eq_zero_iff_of_posDef`,
    `categoricalClassMean`, `empiricalGlobalMean`,
    `dataDrivenTestFeature_categoricalMatrix_eq_sum_sq`,
    `dataDrivenTestFeature_categoricalMatrix_eq_zero_iff`: vanishing characterizations
    under positive definite `Z` (constant `f`) and categorical `Z` (class means equal global mean).
- **Non-vacuity witnesses**:
  - `nonvacuity_symmSinkhorn_and_positivity_witness`: concrete `3 × 3` symmetric positive
    definite kernel `Kb` with non-uniform row sums (hence non-scalar Sinkhorn scaling `D`) and
    positive definite `Ka`, witnessing strict positivity of `dataDrivenTestKernel` and
    `dataDrivenTestFeature` on non-constant features and vanishing on constant features.
  - `nonvacuity_categoricalMatrix_witness`: concrete `3`-sample uneven categorical partition
    witnessing non-constant vanishing when within-class means agree and exact between-class
    variance evaluation when they differ.

## Source correspondence

Read against `TabakTrigilaZhao.tex` (`arXiv:2104.14329v1`),
Section 4:

- Subsection 4.1 (Equations (10)–(14)): `nadarayaWatsonMatrix`, `nadarayaWatsonMatrix_nonneg`,
  `sum_col_nadarayaWatsonMatrix`, `ckdeEstimate`, `centeringMatrix`,
  `ckdeEstimate_sub_mean_eq_sum_centeringMatrix`, `dataDrivenTestKernel`.
- Subsection 4.2 (Equations (17)–(20)): `dataDrivenTestFeature`, `dataDrivenTestVecFeature`,
  `sum_factorized_centered_eq_dataDrivenTestFeature`,
  `dataDrivenTestFeature_eq_zero_iff_of_posDef`,
  `dataDrivenTestFeature_categoricalMatrix_eq_zero_iff`.
- Subsection 4.3 (Sinkhorn factorization `\tilde{Z} = D K D` and categorical matrix `Z_i^j`,
  lines 396–429): `existsUnique_symmetric_sinkhorn_bistochastic`, `symmSinkhornMatrix`,
  `symmSinkhornDiag`, `categoricalMatrix`, `categoricalMatrix_hasMarginals`,
  `categoricalMatrix_mul_self`, `categoricalMatrix_posSemidef`.
- Subsection 4.4 (Proposition 4, Equation (21), centered quadratic form and asymmetric trace
  inner product, lines 430–458): `dotProduct_centeringMatrix_mulVec_eq`,
  `centeringMatrix_quadForm_nonneg_of_quadForm_nonneg`, `centeringMatrix_quadForm_nonneg`,
  `centeringMatrix_posSemidef`, `trace_mul_nonneg_of_posSemidef_of_quadForm_nonneg`,
  `dataDrivenTestKernel_nonneg`, `dataDrivenTestFeature_nonneg`,
  `dataDrivenTestVecFeature_nonneg`, `dataDrivenTest_nonneg_symmSinkhornMatrix`,
  `dataDrivenTest_nonneg_categoricalMatrix`.
- Subsection 4.5 (two-point conditional cost, line 475): `dataDrivenTwoPointCost`.

## Formalization notes

- In Subsection 4.3, item 1 (line 400 of `TabakTrigilaZhao.tex`, `arXiv:2104.14329v1`), the prose
  states that the entries `Z_{ik}` must "add up to zero row-wise", immediately followed by the
  displayed equation `Z_{ik} ≥ 0, ∑_i Z_{ik} = 1` (column sums equal to one, matching the
  normalization of `Z_{ik}` in Equation (11)). Our formalization follows the displayed
  normalization `∑ i, Z i k = 1` in `sum_col_nadarayaWatsonMatrix` and throughout Section 4;
  separately, the centered matrix `C_{il} = Z_{il} - (1 / N) ∑_k Z_{ik}` satisfies row-sum
  vanishing `∑ l, C i l = 0` (`sum_row_centeringMatrix`).
-/

public section

namespace Papers.arxiv_2104_14329

open Matrix
open scoped BigOperators Matrix

/-! ### 1. Nadaraya-Watson CKDE matrix and empirical centering matrix -/

section NadarayaWatsonAndCentering

variable {ι Y : Type*} [Fintype ι]

/-- The Nadaraya-Watson conditional kernel weight matrix
`Z i k = Kb k i / ∑ j, Kb k j`, normalizing the `z`-space kernel matrix `Kb` so that each column `k`
sums to `1` over sample centers `i`. -/
noncomputable def nadarayaWatsonMatrix (Kb : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  of fun i k ↦ Kb k i / ∑ j, Kb k j

/-- Definitional unfolding of `nadarayaWatsonMatrix`. -/
theorem nadarayaWatsonMatrix_def (Kb : Matrix ι ι ℝ) :
    nadarayaWatsonMatrix Kb = of fun i k ↦ Kb k i / ∑ j, Kb k j :=
  (rfl)

@[simp, grind =]
theorem nadarayaWatsonMatrix_apply (Kb : Matrix ι ι ℝ) (i k : ι) :
    nadarayaWatsonMatrix Kb i k = Kb k i / ∑ j, Kb k j :=
  (rfl)

/-- Every entry of `nadarayaWatsonMatrix Kb` is nonnegative when `Kb` has nonnegative entries. -/
theorem nadarayaWatsonMatrix_nonneg {Kb : Matrix ι ι ℝ} (hKb : ∀ i j, 0 ≤ Kb i j) (i k : ι) :
    0 ≤ nadarayaWatsonMatrix Kb i k :=
  div_nonneg (hKb k i) (Finset.sum_nonneg fun j _ ↦ hKb k j)

/-- Every entry of `nadarayaWatsonMatrix Kb` is strictly positive when `Kb` has strictly positive
entries and `ι` is nonempty. -/
theorem nadarayaWatsonMatrix_pos [Nonempty ι] {Kb : Matrix ι ι ℝ} (hKb : ∀ i j, 0 < Kb i j)
    (i k : ι) : 0 < nadarayaWatsonMatrix Kb i k :=
  div_pos (hKb k i) (Finset.sum_pos (fun j _ ↦ hKb k j) Finset.univ_nonempty)

/-- Each column `k` of `nadarayaWatsonMatrix Kb` sums to `1` whenever row `k` of `Kb` has nonzero
sum. -/
theorem sum_col_nadarayaWatsonMatrix {Kb : Matrix ι ι ℝ} {k : ι}
    (hsum : ∑ j, Kb k j ≠ 0) :
    ∑ i, nadarayaWatsonMatrix Kb i k = 1 := by
  simp only [nadarayaWatsonMatrix_apply, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hsum

/-- For a strictly positive kernel matrix `Kb` on a nonempty index set, every column of
`nadarayaWatsonMatrix Kb` sums to `1`. -/
theorem sum_col_nadarayaWatsonMatrix_of_pos [Nonempty ι] {Kb : Matrix ι ι ℝ}
    (hKb : ∀ i j, 0 < Kb i j) (k : ι) :
    ∑ i, nadarayaWatsonMatrix Kb i k = 1 :=
  sum_col_nadarayaWatsonMatrix (Finset.sum_pos (fun j _ ↦ hKb k j) Finset.univ_nonempty).ne'

/-- Conditional kernel density estimate `F(y₀, z_k) = ∑ i, Ka y₀ (y i) * Z i k` at query point `y₀`
and conditioning index `k`. -/
def ckdeEstimate (Ka : Y → Y → ℝ) (y : ι → Y) (Z : Matrix ι ι ℝ) (y₀ : Y) (k : ι) : ℝ :=
  ∑ i, Ka y₀ (y i) * Z i k

/-- Definitional unfolding of `ckdeEstimate`. -/
theorem ckdeEstimate_def (Ka : Y → Y → ℝ) (y : ι → Y) (Z : Matrix ι ι ℝ) (y₀ : Y) (k : ι) :
    ckdeEstimate Ka y Z y₀ k = ∑ i, Ka y₀ (y i) * Z i k :=
  (rfl)

/-- The empirical centering matrix `C i l = Z i l - (1 / card ι) * ∑ k, Z i k` subtracting from
each entry of `Z` its row average across conditioning indices. -/
noncomputable def centeringMatrix (Z : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  of fun i l ↦ Z i l - (1 / (Fintype.card ι : ℝ)) * ∑ k, Z i k

/-- Definitional unfolding of `centeringMatrix`. -/
theorem centeringMatrix_def (Z : Matrix ι ι ℝ) :
    centeringMatrix Z = of fun i l ↦ Z i l - (1 / (Fintype.card ι : ℝ)) * ∑ k, Z i k :=
  (rfl)

@[simp, grind =]
theorem centeringMatrix_apply (Z : Matrix ι ι ℝ) (i l : ι) :
    centeringMatrix Z i l = Z i l - (1 / (Fintype.card ι : ℝ)) * ∑ k, Z i k :=
  (rfl)

/-- Every row of `centeringMatrix Z` sums to `0` on a nonempty finite index set. -/
theorem sum_row_centeringMatrix [Nonempty ι] (Z : Matrix ι ι ℝ) (i : ι) :
    ∑ l, centeringMatrix Z i l = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [centeringMatrix_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [hcard]
  ring

/-- When row `i` of `Z` sums to `1` (in particular when `Z` is bistochastic), the `(i, l)` entry of
`centeringMatrix Z` simplifies to `Z i l - 1 / card ι`. -/
theorem centeringMatrix_apply_of_sum_row_eq_one {Z : Matrix ι ι ℝ} {i : ι}
    (hrow : ∑ k, Z i k = 1) (l : ι) :
    centeringMatrix Z i l = Z i l - 1 / (Fintype.card ι : ℝ) := by
  rw [centeringMatrix_apply, hrow, mul_one]

/-- Empirical centering identity: subtracting the empirical `z`-average from `ckdeEstimate` at
`y₀` expresses the centered conditional density estimate via `centeringMatrix Z`. -/
theorem ckdeEstimate_sub_mean_eq_sum_centeringMatrix (Ka : Y → Y → ℝ) (y : ι → Y)
    (Z : Matrix ι ι ℝ) (y₀ : Y) (l : ι) :
    ckdeEstimate Ka y Z y₀ l - (1 / (Fintype.card ι : ℝ)) * ∑ k, ckdeEstimate Ka y Z y₀ k =
      ∑ i, Ka y₀ (y i) * centeringMatrix Z i l := by
  simp only [ckdeEstimate_def, centeringMatrix_apply, mul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  ring

end NadarayaWatsonAndCentering

/-! ### 2. Symmetric Sinkhorn bistochastic factorization and categorical factor matrix -/

section SymmetricSinkhorn

variable {ι : Type*} [Fintype ι]

/-- Entrywise diagonal scaling `IsDiagonalScaling Z K u v` is equivalent to the matrix product
identity `Z = diagonal u * K * diagonal v`. -/
theorem isDiagonalScaling_iff_eq_diagonal_mul_diagonal [DecidableEq ι]
    (Z K : Matrix ι ι ℝ) (u v : ι → ℝ) :
    IsDiagonalScaling Z K u v ↔ Z = diagonal u * K * diagonal v := by
  rw [isDiagonalScaling_def]
  constructor
  · intro h
    ext i j
    rw [mul_diagonal, diagonal_mul, h i j]
  · intro h i j
    rw [h, mul_diagonal, diagonal_mul]

/-- If `d` has strictly positive entries, left-multiplying by `diagonal d` is injective on
vectors. -/
private lemma mulVec_diagonal_injective [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    Function.Injective (diagonal d).mulVec := by
  intro x y hxy
  ext i
  have hi : (diagonal d *ᵥ x) i = (diagonal d *ᵥ y) i := congrFun hxy i
  rw [mulVec_diagonal, mulVec_diagonal] at hi
  exact mul_left_cancel₀ (hd i).ne' hi

omit [Fintype ι] in
variable [Finite ι] in
/-- Under symmetric diagonal scaling `IsDiagonalScaling Z K d d`, positive semidefiniteness
transfers from `K` to `Z`. -/
theorem posSemidef_of_isDiagonalScaling {Z K : Matrix ι ι ℝ} {d : ι → ℝ}
    (hZ : IsDiagonalScaling Z K d d) (hK : K.PosSemidef) : Z.PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  have hEq : Z = (diagonal d)ᴴ * K * diagonal d := by
    rw [(isDiagonalScaling_iff_eq_diagonal_mul_diagonal Z K d d).mp hZ,
      conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  rw [hEq]
  exact hK.conjTranspose_mul_mul_same (diagonal d)

omit [Fintype ι] in
variable [Finite ι] in
/-- Under symmetric diagonal scaling `IsDiagonalScaling Z K d d` with strictly positive diagonal
factors `d`, positive definiteness transfers from `K` to `Z`. -/
theorem posDef_of_isDiagonalScaling {Z K : Matrix ι ι ℝ} {d : ι → ℝ}
    (hZ : IsDiagonalScaling Z K d d) (hd : ∀ i, 0 < d i) (hK : K.PosDef) : Z.PosDef := by
  classical
  have := Fintype.ofFinite ι
  have hEq : Z = (diagonal d)ᴴ * K * diagonal d := by
    rw [(isDiagonalScaling_iff_eq_diagonal_mul_diagonal Z K d d).mp hZ,
      conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  rw [hEq]
  exact hK.conjTranspose_mul_mul_same (mulVec_diagonal_injective hd)

/-- **Symmetric Sinkhorn–Knopp bistochastic factorization**: for a symmetric strictly positive
matrix `K`, there exists a unique matrix `Z` that is bistochastic (nonnegative with unit row and
column sums) and arises from `K` via symmetric positive diagonal scaling `Z_{ij} = d_i K_{ij} d_j`.
-/
theorem existsUnique_symmetric_sinkhorn_bistochastic {K : Matrix ι ι ℝ}
    (hK_symm : Kᵀ = K) (hK_pos : ∀ i j, 0 < K i j) :
    ∃! Z : Matrix ι ι ℝ,
      ((∀ i j, 0 ≤ Z i j) ∧ HasMarginals Z (fun _ ↦ 1) (fun _ ↦ 1)) ∧
        ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ IsDiagonalScaling Z K d d := by
  by_cases hι : Nonempty ι
  · obtain ⟨u, v, hu, hv, hrow, hcol⟩ :=
      exists_sinkhorn_scaling hK_pos (a := fun _ : ι ↦ (1 : ℝ)) (b := fun _ : ι ↦ (1 : ℝ))
        (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) rfl
    set P : Matrix ι ι ℝ := of fun i j ↦ u i * K i j * v j
    have hP_scale : IsDiagonalScaling P K u v :=
      (isDiagonalScaling_def P K u v).mpr fun _ _ ↦ rfl
    have hP_marg : HasMarginals P (fun _ ↦ 1) (fun _ ↦ 1) :=
      hP_scale.hasMarginals (fun _ ↦ 1) (fun _ ↦ 1) hrow hcol
    have hPt_scale : IsDiagonalScaling Pᵀ K v u := by
      simpa only [hK_symm] using hP_scale.transpose
    have hP_rc : (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1) :=
      (hasMarginals_def P (fun _ ↦ 1) (fun _ ↦ 1)).mp hP_marg
    have hPt_marg : HasMarginals Pᵀ (fun _ ↦ 1) (fun _ ↦ 1) :=
      (hasMarginals_def Pᵀ (fun _ ↦ 1) (fun _ ↦ 1)).mpr
        ⟨fun i ↦ hP_rc.2 i, fun j ↦ hP_rc.1 j⟩
    have hPt_eq : Pᵀ = P :=
      hPt_scale.eq_of_hasMarginals hP_scale hK_pos hv hu hu hv hPt_marg hP_marg
    have hvu_scale : IsDiagonalScaling P K v u := by
      simpa only [hPt_eq] using hPt_scale
    obtain ⟨r, hr_ne, hru, hrv⟩ :=
      hvu_scale.exists_eq_rescale_factors hP_scale (fun i j ↦ (hK_pos i j).ne')
        (fun i ↦ (hu i).ne') (fun j ↦ (hv j).ne')
    obtain ⟨i₀⟩ := hι
    have hr_pos : 0 < r := by
      have hvi₀ : 0 < r * u i₀ := hru i₀ ▸ hv i₀
      exact pos_of_mul_pos_left hvi₀ (hu i₀).le
    set d : ι → ℝ := fun i ↦ Real.sqrt r * u i
    have hd_pos : ∀ i, 0 < d i := fun i ↦ mul_pos (Real.sqrt_pos.mpr hr_pos) (hu i)
    have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr_pos.le
    have hP_symm_scale : IsDiagonalScaling P K d d := by
      rw [isDiagonalScaling_def]
      intro i j
      calc
        P i j = u i * K i j * v j := rfl
        _ = u i * K i j * (r * u j) := by rw [hru j]
        _ = u i * K i j * ((Real.sqrt r * Real.sqrt r) * u j) := by rw [hsq]
        _ = d i * K i j * d j := by dsimp only [d]; ring
    have hP_nonneg : ∀ i j, 0 ≤ P i j := fun i j ↦ (hP_scale.pos hK_pos hu hv i j).le
    refine ⟨P, ⟨⟨hP_nonneg, hP_marg⟩, ⟨d, hd_pos, hP_symm_scale⟩⟩, ?_⟩
    rintro Z ⟨⟨_, hZ_marg⟩, ⟨d', hd'_pos, hZ_scale⟩⟩
    exact hZ_scale.eq_of_hasMarginals hP_symm_scale hK_pos hd'_pos hd'_pos hd_pos hd_pos
      hZ_marg hP_marg
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have h0_marg : HasMarginals (0 : Matrix ι ι ℝ) (fun _ ↦ 1) (fun _ ↦ 1) :=
      (hasMarginals_def _ _ _).mpr ⟨fun i ↦ isEmptyElim i, fun j ↦ isEmptyElim j⟩
    have h0_scale : IsDiagonalScaling (0 : Matrix ι ι ℝ) K (fun _ ↦ 1) (fun _ ↦ 1) :=
      (isDiagonalScaling_def _ _ _ _).mpr fun i ↦ isEmptyElim i
    refine ⟨0, ⟨⟨fun i ↦ isEmptyElim i, h0_marg⟩, ⟨fun _ ↦ 1, fun i ↦ isEmptyElim i, h0_scale⟩⟩,
      ?_⟩
    intro Z _
    ext i
    exact isEmptyElim i

/-- The unique bistochastic matrix `Z = D K D` associated to a symmetric strictly positive kernel
matrix `K` by `existsUnique_symmetric_sinkhorn_bistochastic`. -/
noncomputable def symmSinkhornMatrix {K : Matrix ι ι ℝ}
    (hK_symm : Kᵀ = K) (hK_pos : ∀ i j, 0 < K i j) : Matrix ι ι ℝ :=
  (existsUnique_symmetric_sinkhorn_bistochastic hK_symm hK_pos).choose

/-- Positive diagonal scaling factors `d` satisfying
`IsDiagonalScaling (symmSinkhornMatrix hK_symm hK_pos) K d d`. -/
noncomputable def symmSinkhornDiag {K : Matrix ι ι ℝ}
    (hK_symm : Kᵀ = K) (hK_pos : ∀ i j, 0 < K i j) : ι → ℝ :=
  (existsUnique_symmetric_sinkhorn_bistochastic hK_symm hK_pos).choose_spec.1.2.choose

/-- Every entry of `symmSinkhornDiag` is strictly positive. -/
theorem symmSinkhornDiag_pos {K : Matrix ι ι ℝ}
    (hK_symm : Kᵀ = K) (hK_pos : ∀ i j, 0 < K i j) (i : ι) :
    0 < symmSinkhornDiag hK_symm hK_pos i :=
  (existsUnique_symmetric_sinkhorn_bistochastic hK_symm hK_pos).choose_spec.1.2.choose_spec.1 i

/-- `symmSinkhornMatrix` is the symmetric diagonal scaling of `K` by `symmSinkhornDiag`. -/
theorem symmSinkhornMatrix_isDiagonalScaling {K : Matrix ι ι ℝ}
    (hK_symm : Kᵀ = K) (hK_pos : ∀ i j, 0 < K i j) :
    IsDiagonalScaling (symmSinkhornMatrix hK_symm hK_pos) K
      (symmSinkhornDiag hK_symm hK_pos) (symmSinkhornDiag hK_symm hK_pos) :=
  (existsUnique_symmetric_sinkhorn_bistochastic hK_symm hK_pos).choose_spec.1.2.choose_spec.2

/-- Explicit matrix factorization `symmSinkhornMatrix = diagonal d * K * diagonal d`. -/
theorem symmSinkhornMatrix_eq_mul [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hK_symm : Kᵀ = K) (hK_pos : ∀ i j, 0 < K i j) :
    symmSinkhornMatrix hK_symm hK_pos =
      diagonal (symmSinkhornDiag hK_symm hK_pos) * K *
        diagonal (symmSinkhornDiag hK_symm hK_pos) :=
  (isDiagonalScaling_iff_eq_diagonal_mul_diagonal _ _ _ _).mp
    (symmSinkhornMatrix_isDiagonalScaling hK_symm hK_pos)

/-- `symmSinkhornMatrix` has unit row sums and unit column sums. -/
theorem symmSinkhornMatrix_hasMarginals {K : Matrix ι ι ℝ}
    (hK_symm : Kᵀ = K) (hK_pos : ∀ i j, 0 < K i j) :
    HasMarginals (symmSinkhornMatrix hK_symm hK_pos) (fun _ ↦ 1) (fun _ ↦ 1) :=
  (existsUnique_symmetric_sinkhorn_bistochastic hK_symm hK_pos).choose_spec.1.1.2

/-- Every entry of `symmSinkhornMatrix` is strictly positive. -/
theorem symmSinkhornMatrix_pos {K : Matrix ι ι ℝ}
    (hK_symm : Kᵀ = K) (hK_pos : ∀ i j, 0 < K i j) (i j : ι) :
    0 < symmSinkhornMatrix hK_symm hK_pos i j :=
  (symmSinkhornMatrix_isDiagonalScaling hK_symm hK_pos).pos hK_pos
    (symmSinkhornDiag_pos hK_symm hK_pos) (symmSinkhornDiag_pos hK_symm hK_pos) i j

/-- Every entry of `symmSinkhornMatrix` is nonnegative. -/
theorem symmSinkhornMatrix_nonneg {K : Matrix ι ι ℝ}
    (hK_symm : Kᵀ = K) (hK_pos : ∀ i j, 0 < K i j) (i j : ι) :
    0 ≤ symmSinkhornMatrix hK_symm hK_pos i j :=
  (symmSinkhornMatrix_pos hK_symm hK_pos i j).le

/-- `symmSinkhornMatrix` is symmetric (`Zᵀ = Z`). -/
@[simp]
theorem symmSinkhornMatrix_transpose {K : Matrix ι ι ℝ}
    (hK_symm : Kᵀ = K) (hK_pos : ∀ i j, 0 < K i j) :
    (symmSinkhornMatrix hK_symm hK_pos)ᵀ = symmSinkhornMatrix hK_symm hK_pos := by
  have hscale :=
    (isDiagonalScaling_def _ _ _ _).mp (symmSinkhornMatrix_isDiagonalScaling hK_symm hK_pos)
  ext i j
  have hKji : K j i = K i j := by
    simpa only [transpose_apply] using congrFun (congrFun hK_symm i) j
  rw [transpose_apply, hscale j i, hscale i j, hKji]
  ring

/-- If `K` is positive semidefinite and strictly positive, its symmetric Sinkhorn bistochastic
matrix is positive semidefinite. -/
theorem symmSinkhornMatrix_posSemidef {K : Matrix ι ι ℝ}
    (hK_psd : K.PosSemidef) (hK_pos : ∀ i j, 0 < K i j) :
    (symmSinkhornMatrix hK_psd.isHermitian.isSymm.eq hK_pos).PosSemidef :=
  posSemidef_of_isDiagonalScaling
    (symmSinkhornMatrix_isDiagonalScaling hK_psd.isHermitian.isSymm.eq hK_pos) hK_psd

/-- If `K` is positive definite and strictly positive, its symmetric Sinkhorn bistochastic matrix
is positive definite. -/
theorem symmSinkhornMatrix_posDef {K : Matrix ι ι ℝ}
    (hK_pd : K.PosDef) (hK_pos : ∀ i j, 0 < K i j) :
    (symmSinkhornMatrix hK_pd.isHermitian.isSymm.eq hK_pos).PosDef :=
  posDef_of_isDiagonalScaling
    (symmSinkhornMatrix_isDiagonalScaling hK_pd.isHermitian.isSymm.eq hK_pos)
    (symmSinkhornDiag_pos hK_pd.isHermitian.isSymm.eq hK_pos) hK_pd

/-- Uniqueness characterization: any bistochastic matrix obtained from `K` by positive diagonal
scaling (even with a priori distinct row and column factors `u, v`) equals `symmSinkhornMatrix`. -/
theorem eq_symmSinkhornMatrix_of_bistochastic {Z K : Matrix ι ι ℝ} {u v : ι → ℝ}
    (hK_symm : Kᵀ = K) (hK_pos : ∀ i j, 0 < K i j)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hZ_scale : IsDiagonalScaling Z K u v)
    (hZ_marg : HasMarginals Z (fun _ ↦ 1) (fun _ ↦ 1)) :
    Z = symmSinkhornMatrix hK_symm hK_pos :=
  hZ_scale.eq_of_hasMarginals (symmSinkhornMatrix_isDiagonalScaling hK_symm hK_pos) hK_pos
    hu hv (symmSinkhornDiag_pos hK_symm hK_pos) (symmSinkhornDiag_pos hK_symm hK_pos)
    hZ_marg (symmSinkhornMatrix_hasMarginals hK_symm hK_pos)

end SymmetricSinkhorn

section CategoricalMatrix

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- The categorical factor weight matrix
`Z i j = if z i = z j then 1 / |{k | z k = z i}| else 0`, assigning uniform within-class weights
and zero weight across distinct classes. -/
noncomputable def categoricalMatrix (z : ι → α) : Matrix ι ι ℝ :=
  of fun i j ↦
    if z i = z j then (1 : ℝ) / ((Finset.univ.filter fun k ↦ z k = z i).card : ℝ) else 0

/-- Definitional unfolding of `categoricalMatrix`. -/
theorem categoricalMatrix_def (z : ι → α) :
    categoricalMatrix z =
      of fun i j ↦
        if z i = z j then (1 : ℝ) / ((Finset.univ.filter fun k ↦ z k = z i).card : ℝ) else 0 :=
  (rfl)

@[simp, grind =]
theorem categoricalMatrix_apply (z : ι → α) (i j : ι) :
    categoricalMatrix z i j =
      if z i = z j then (1 : ℝ) / ((Finset.univ.filter fun k ↦ z k = z i).card : ℝ) else 0 :=
  (rfl)

private lemma card_filter_eq_pos (z : ι → α) (i : ι) :
    0 < ((Finset.univ.filter fun k ↦ z k = z i).card : ℝ) := by
  have hpos : 0 < (Finset.univ.filter fun k ↦ z k = z i).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  exact Nat.cast_pos.mpr hpos

/-- `categoricalMatrix z` is symmetric (`(categoricalMatrix z)ᵀ = categoricalMatrix z`). -/
@[simp]
theorem categoricalMatrix_transpose (z : ι → α) :
    (categoricalMatrix z)ᵀ = categoricalMatrix z := by
  ext i j
  rw [transpose_apply, categoricalMatrix_apply, categoricalMatrix_apply]
  by_cases h : z i = z j
  · have hfilt : (Finset.univ.filter fun k ↦ z k = z j) =
        Finset.univ.filter fun k ↦ z k = z i := by
      ext k
      simp [h]
    simp [h, hfilt]
  · have h' : z j ≠ z i := Ne.symm h
    simp [h, h']

/-- `categoricalMatrix z` satisfies `IsSymm`. -/
theorem categoricalMatrix_isSymm (z : ι → α) : (categoricalMatrix z).IsSymm :=
  categoricalMatrix_transpose z

/-- Every entry of `categoricalMatrix z` is nonnegative. -/
theorem categoricalMatrix_nonneg (z : ι → α) (i j : ι) :
    0 ≤ categoricalMatrix z i j := by
  rw [categoricalMatrix_apply]
  split_ifs
  · exact div_nonneg zero_le_one (card_filter_eq_pos z i).le
  · exact le_rfl

/-- `categoricalMatrix z` is bistochastic: every row sum and every column sum equals `1`. -/
theorem categoricalMatrix_hasMarginals (z : ι → α) :
    HasMarginals (categoricalMatrix z) (fun _ ↦ 1) (fun _ ↦ 1) := by
  have hrow : ∀ i, ∑ j, categoricalMatrix z i j = 1 := by
    intro i
    simp only [categoricalMatrix_apply]
    have h :
        (∑ j, if z i = z j then
          (1 : ℝ) / ((Finset.univ.filter fun k ↦ z k = z i).card : ℝ) else 0) =
          ∑ j ∈ Finset.univ.filter (fun k ↦ z k = z i),
            (1 : ℝ) / ((Finset.univ.filter fun k ↦ z k = z i).card : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp [eq_comm]
    rw [h, Finset.sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel (card_filter_eq_pos z i).ne'
  refine (hasMarginals_def _ _ _).mpr ⟨hrow, fun j ↦ ?_⟩
  have hsymm : ∀ i, categoricalMatrix z i j = categoricalMatrix z j i := fun i ↦ by
    simpa only [transpose_apply] using congrFun (congrFun (categoricalMatrix_transpose z) j) i
  simp_rw [hsymm]
  exact hrow j

/-- `categoricalMatrix z` is idempotent (`Z * Z = Z`), hence an orthogonal projection matrix. -/
@[simp]
theorem categoricalMatrix_mul_self (z : ι → α) :
    categoricalMatrix z * categoricalMatrix z = categoricalMatrix z := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : z i = z j
  · set s := Finset.univ.filter fun k ↦ z k = z i
    have hfilt : (Finset.univ.filter fun k ↦ z k = z j) = s := by
      ext k
      simp [s, hij]
    have hs : (s.card : ℝ) ≠ 0 := (card_filter_eq_pos z i).ne'
    have hterm : ∀ k : ι, categoricalMatrix z i k * categoricalMatrix z k j =
        if k ∈ s then ((1 : ℝ) / (s.card : ℝ)) ^ 2 else 0 := by
      intro k
      rw [categoricalMatrix_apply, categoricalMatrix_apply]
      by_cases hk : z k = z i
      · have h1 : z i = z k := hk.symm
        have h2 : z k = z j := hk.trans hij
        have hfk : (Finset.univ.filter fun m ↦ z m = z k) = s := by
          ext m
          simp [s, hk]
        have hmem : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          ite_eq_left_iff.mpr fun h ↦ absurd hmem h, hfk, sq]
      · have h1 : z i ≠ z k := fun h ↦ hk h.symm
        have hmem : k ∉ s := fun hm ↦ hk (Finset.mem_filter.mp hm).2
        simp only [h1, hmem, ↓reduceIte, zero_mul]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, categoricalMatrix_apply]
    simp only [hij, ↓reduceIte, hfilt]
    field_simp [hs]
  · refine (Finset.sum_eq_zero fun k _ ↦ ?_).trans ?_
    · rw [categoricalMatrix_apply, categoricalMatrix_apply]
      by_cases h1 : z i = z k
      · have h2 : z k ≠ z j := fun hkj ↦ hij (h1.trans hkj)
        simp only [h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
    · simp only [categoricalMatrix_apply, hij, ↓reduceIte]

/-- `categoricalMatrix z` is positive semidefinite (`Z = Zᴴ * Z`). -/
theorem categoricalMatrix_posSemidef (z : ι → α) : (categoricalMatrix z).PosSemidef := by
  have h : categoricalMatrix z = (categoricalMatrix z)ᴴ * categoricalMatrix z := by
    rw [conjTranspose_eq_transpose_of_trivial, categoricalMatrix_transpose,
      categoricalMatrix_mul_self]
  rw [h]
  exact posSemidef_conjTranspose_mul_self (categoricalMatrix z)

end CategoricalMatrix

/-! ### 3. Data-driven test functionals and two-point conditional cost -/

section DataDrivenObjectives

variable {ι X Y : Type*} [Fintype ι]

/-- Data-driven kernel test functional `L_F = ∑ i, ∑ l, Ka l i * centeringMatrix Z i l` for
Problem 1 (Equation (14)). -/
noncomputable def dataDrivenTestKernel (Ka Z : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ l, Ka l i * centeringMatrix Z i l

/-- Definitional unfolding of `dataDrivenTestKernel`. -/
theorem dataDrivenTestKernel_def (Ka Z : Matrix ι ι ℝ) :
    dataDrivenTestKernel Ka Z = ∑ i, ∑ l, Ka l i * centeringMatrix Z i l :=
  (rfl)

/-- `dataDrivenTestKernel Ka Z` equals the matrix trace `(Ka * centeringMatrix Z).trace`. -/
theorem dataDrivenTestKernel_eq_trace (Ka Z : Matrix ι ι ℝ) :
    dataDrivenTestKernel Ka Z = (Ka * centeringMatrix Z).trace := by
  rw [dataDrivenTestKernel_def, trace, Finset.sum_comm]
  rfl

/-- Data-driven scalar feature test functional `L_F = ∑ i, ∑ k, f i * f k * centeringMatrix Z k i`
for Problem 2 (Equation (19)). -/
noncomputable def dataDrivenTestFeature (f : ι → ℝ) (Z : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ k, f i * f k * centeringMatrix Z k i

/-- Definitional unfolding of `dataDrivenTestFeature`. -/
theorem dataDrivenTestFeature_def (f : ι → ℝ) (Z : Matrix ι ι ℝ) :
    dataDrivenTestFeature f Z = ∑ i, ∑ k, f i * f k * centeringMatrix Z k i :=
  (rfl)

/-- `dataDrivenTestFeature f Z` equals the quadratic form `f ⬝ᵥ (centeringMatrix Z *ᵥ f)`. -/
theorem dataDrivenTestFeature_eq_dotProduct (f : ι → ℝ) (Z : Matrix ι ι ℝ) :
    dataDrivenTestFeature f Z = f ⬝ᵥ (centeringMatrix Z *ᵥ f) := by
  rw [dataDrivenTestFeature_def, dot_mulVec_eq_sum_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Data-driven vectorial feature test functional `∑ l, dataDrivenTestFeature (f l) Z`
for `m` feature components (Equation (20)). -/
noncomputable def dataDrivenTestVecFeature {m : ℕ} (f : Fin m → ι → ℝ) (Z : Matrix ι ι ℝ) : ℝ :=
  ∑ l : Fin m, dataDrivenTestFeature (f l) Z

/-- Definitional unfolding of `dataDrivenTestVecFeature`. -/
theorem dataDrivenTestVecFeature_def {m : ℕ} (f : Fin m → ι → ℝ) (Z : Matrix ι ι ℝ) :
    dataDrivenTestVecFeature f Z = ∑ l : Fin m, dataDrivenTestFeature (f l) Z :=
  (rfl)

/-- Exact algebraic derivation of the feature test component (Equation (18)): substituting the
empirical conditional expectation `g_k = ∑ m, f_m Z_{mk}` into the factorized test function
`F_{ik} = λ f_i g_k` yields
`∑ i, (F_{ii} - (1 / N) ∑ j, F_{ij}) = λ * dataDrivenTestFeature f Z`. -/
theorem sum_factorized_centered_eq_dataDrivenTestFeature (lam : ℝ) (f : ι → ℝ)
    (Z : Matrix ι ι ℝ) :
    (let g : ι → ℝ := fun k ↦ ∑ m, f m * Z m k
     let F : ι → ι → ℝ := fun i k ↦ lam * f i * g k
     ∑ i, (F i i - (1 / (Fintype.card ι : ℝ)) * ∑ j, F i j)) =
      lam * dataDrivenTestFeature f Z := by
  dsimp only
  rw [dataDrivenTestFeature_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsumj : ∑ j, lam * f i * ∑ m, f m * Z m j =
      lam * f i * ∑ m, f m * ∑ j, Z m j := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsumj]
  have hrhs : lam * ∑ k, f i * f k * centeringMatrix Z k i =
      lam * f i * ∑ k, f k * centeringMatrix Z k i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrhs]
  have hsub : (∑ k, f k * centeringMatrix Z k i) =
      (∑ k, f k * Z k i) - (1 / (Fintype.card ι : ℝ)) * ∑ k, f k * ∑ j, Z k j := by
    simp only [centeringMatrix_apply, mul_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsub]
  ring

/-- Sample-based two-point conditional cost functional (Section 4.5):
`(1 / card ι ^ 2) * ∑ i, ∑ j, c (x i) (y i) (x j) (y j) * Z i j`. -/
noncomputable def dataDrivenTwoPointCost (c : X → Y → X → Y → ℝ) (x : ι → X) (y : ι → Y)
    (Z : Matrix ι ι ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ) ^ 2) * ∑ i, ∑ j, c (x i) (y i) (x j) (y j) * Z i j

/-- Definitional unfolding of `dataDrivenTwoPointCost`. -/
theorem dataDrivenTwoPointCost_def (c : X → Y → X → Y → ℝ) (x : ι → X) (y : ι → Y)
    (Z : Matrix ι ι ℝ) :
    dataDrivenTwoPointCost c x y Z =
      (1 / (Fintype.card ι : ℝ) ^ 2) * ∑ i, ∑ j, c (x i) (y i) (x j) (y j) * Z i j :=
  (rfl)

/-- If the two-point cost kernel `c` and weight matrix `Z` are entrywise nonnegative, then
`dataDrivenTwoPointCost c x y Z` is nonnegative. -/
theorem dataDrivenTwoPointCost_nonneg {c : X → Y → X → Y → ℝ} {x : ι → X} {y : ι → Y}
    {Z : Matrix ι ι ℝ} (hc : ∀ i j, 0 ≤ c (x i) (y i) (x j) (y j))
    (hZ : ∀ i j, 0 ≤ Z i j) :
    0 ≤ dataDrivenTwoPointCost c x y Z := by
  rw [dataDrivenTwoPointCost_def]
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc i j) (hZ i j)

end DataDrivenObjectives

/-! ### 4. Proposition 4: Positivity of `L_F` and equality characterizations -/

section PositivityAndEquality

variable {ι : Type*} [Fintype ι]

/-- Empirical global mean `(∑ j, x j) / card ι` of a sample vector `x : ι → ℝ`. -/
noncomputable def empiricalGlobalMean (x : ι → ℝ) : ℝ :=
  (∑ j, x j) / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `empiricalGlobalMean`. -/
theorem empiricalGlobalMean_def (x : ι → ℝ) :
    empiricalGlobalMean x = (∑ j, x j) / (Fintype.card ι : ℝ) :=
  (rfl)

/-- Centered quadratic-form identity (Section 4.4): whenever every column of `Z` sums to `1`,
`x ⬝ᵥ (centeringMatrix Z *ᵥ x) = (x - x̄) ⬝ᵥ (Z *ᵥ (x - x̄))` for `x̄ = empiricalGlobalMean x`,
without requiring `Z` or `centeringMatrix Z` to be symmetric. -/
theorem dotProduct_centeringMatrix_mulVec_eq [Nonempty ι] {Z : Matrix ι ι ℝ}
    (hcol : ∀ k, ∑ i, Z i k = 1) (x : ι → ℝ) :
    x ⬝ᵥ (centeringMatrix Z *ᵥ x) =
      (fun i ↦ x i - empiricalGlobalMean x) ⬝ᵥ
        (Z *ᵥ fun i ↦ x i - empiricalGlobalMean x) := by
  set xBar : ℝ := empiricalGlobalMean x
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_xBar : ∑ j : ι, x j = (Fintype.card ι : ℝ) * xBar := by
    dsimp only [xBar]
    rw [empiricalGlobalMean_def, mul_div_cancel₀ _ hcard]
  have hsum_sub : ∑ i : ι, (x i - xBar) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_xBar, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      sub_self]
  rw [dot_mulVec_eq_sum_sum, dot_mulVec_eq_sum_sum]
  have hlhs : (∑ j, ∑ i, x i * centeringMatrix Z i j * x j) =
      (∑ k, ∑ i, x i * Z i k * x k) - xBar * ∑ k, ∑ i, x i * Z i k := by
    simp only [centeringMatrix_apply]
    have hsplit : ∀ j : ι, (∑ i, x i * (Z i j - 1 / (Fintype.card ι : ℝ) * ∑ k, Z i k) * x j) =
        (∑ i, x i * Z i j * x j) -
          x j * (1 / (Fintype.card ι : ℝ)) * ∑ i, x i * ∑ k, Z i k := by
      intro j
      trans ∑ i, (x i * Z i j * x j -
          x j * (1 / (Fintype.card ι : ℝ)) * (x i * ∑ k, Z i k))
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_mul, ← Finset.sum_mul, hsum_xBar]
    have hcancel : (Fintype.card ι : ℝ) * xBar * (1 / (Fintype.card ι : ℝ)) = xBar := by
      field_simp [hcard]
    rw [hcancel]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hrhs : (∑ k, ∑ i, (x i - xBar) * Z i k * (x k - xBar)) =
      (∑ k, ∑ i, x i * Z i k * (x k - xBar)) -
        xBar * ∑ k, (∑ i, Z i k) * (x k - xBar) := by
    have hinner : ∀ k : ι,
        (∑ i, (x i - xBar) * Z i k * (x k - xBar)) =
          (∑ i, x i * Z i k * (x k - xBar)) - xBar * ((∑ i, Z i k) * (x k - xBar)) := by
      intro k
      trans ∑ i, (x i * Z i k * (x k - xBar) - xBar * (Z i k * (x k - xBar)))
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul (f := fun i ↦ Z i k)]
    simp_rw [hinner]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hzero_term : ∑ k, (∑ i, Z i k) * (x k - xBar) = 0 := by
    simp_rw [hcol, one_mul]
    exact hsum_sub
  rw [hlhs, hrhs, hzero_term, mul_zero, sub_zero]
  have hdiff : (∑ k, ∑ i, x i * Z i k * (x k - xBar)) =
      (∑ k, ∑ i, x i * Z i k * x k) - xBar * ∑ k, ∑ i, x i * Z i k := by
    trans ∑ k, ((∑ i, x i * Z i k * x k) - xBar * ∑ i, x i * Z i k)
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hdiff]

/-- Quadratic-form nonnegativity of `centeringMatrix Z` (Equation (21)): for any matrix `Z`
(symmetric or not) with column sums `1` and nonnegative quadratic form `∀ v, 0 ≤ v ⬝ᵥ (Z *ᵥ v)`,
we have `∀ x, 0 ≤ x ⬝ᵥ (centeringMatrix Z *ᵥ x)`. -/
theorem centeringMatrix_quadForm_nonneg_of_quadForm_nonneg {Z : Matrix ι ι ℝ}
    (hZ : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ (Z *ᵥ v)) (hcol : ∀ k, ∑ i, Z i k = 1) (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ (centeringMatrix Z *ᵥ x) := by
  by_cases hι : Nonempty ι
  · rw [dotProduct_centeringMatrix_mulVec_eq hcol x]
    exact hZ _
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    simp [dotProduct]

/-- Specialization of `centeringMatrix_quadForm_nonneg_of_quadForm_nonneg` to positive semidefinite
`Z` with column sums `1`. -/
theorem centeringMatrix_quadForm_nonneg {Z : Matrix ι ι ℝ}
    (hZ : Z.PosSemidef) (hcol : ∀ k, ∑ i, Z i k = 1) (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ (centeringMatrix Z *ᵥ x) :=
  centeringMatrix_quadForm_nonneg_of_quadForm_nonneg
    (fun v ↦ by simpa only [star_trivial] using hZ.dotProduct_mulVec_nonneg v) hcol x

/-- If `Z` is symmetric and has column sums `1`, then `centeringMatrix Z` is also symmetric
(since every row sum of `Z` is `1`, so `centeringMatrix Z i l = Z i l - 1 / N`). -/
theorem centeringMatrix_isSymm {Z : Matrix ι ι ℝ}
    (hZ_symm : Z.IsSymm) (hcol : ∀ k, ∑ i, Z i k = 1) :
    (centeringMatrix Z).IsSymm := by
  have hrow : ∀ i, ∑ k, Z i k = 1 := fun i ↦ by
    have htr : ∀ k, Z i k = Z k i := fun k ↦ hZ_symm.apply k i
    simp_rw [htr]
    exact hcol i
  ext i l
  rw [transpose_apply, centeringMatrix_apply_of_sum_row_eq_one (hrow l) i,
    centeringMatrix_apply_of_sum_row_eq_one (hrow i) l, hZ_symm.apply i l]

/-- If `Z` is positive semidefinite and has column sums `1`, then `centeringMatrix Z` is
positive semidefinite. -/
theorem centeringMatrix_posSemidef {Z : Matrix ι ι ℝ}
    (hZ : Z.PosSemidef) (hcol : ∀ k, ∑ i, Z i k = 1) :
    (centeringMatrix Z).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [isHermitian_iff_isSymm]
    exact centeringMatrix_isSymm hZ.isHermitian.isSymm hcol
  · simpa only [star_trivial] using centeringMatrix_quadForm_nonneg hZ hcol x

/-- Spectral expansion of `(A * C).trace` along the orthonormal eigenbasis of a real symmetric
matrix `A`. -/
private lemma trace_mul_eq_sum_eigenvalues_quadForm [DecidableEq ι] {A C : Matrix ι ι ℝ}
    (hA : A.IsHermitian) :
    (A * C).trace =
      ∑ r, hA.eigenvalues r *
        ((fun i ↦ (hA.eigenvectorUnitary : Matrix ι ι ℝ) i r) ⬝ᵥ
          (C *ᵥ fun j ↦ (hA.eigenvectorUnitary : Matrix ι ι ℝ) j r)) := by
  simp only [trace, diag_apply, Matrix.mul_apply, dot_mulVec_eq_sum_sum]
  have hexp : ∀ i l, A i l =
      ∑ r, hA.eigenvalues r * (hA.eigenvectorUnitary : Matrix ι ι ℝ) i r *
        (hA.eigenvectorUnitary : Matrix ι ι ℝ) l r := fun i l ↦ by
    simpa only [RCLike.ofReal_real_eq_id, id_eq, star_trivial] using
      hA.apply_eq_sum_eigenvalues i l
  have hswap1 :
      (∑ i, ∑ l, A i l * C l i) =
        ∑ i, ∑ r, ∑ l,
          hA.eigenvalues r * (hA.eigenvectorUnitary : Matrix ι ι ℝ) i r *
            (hA.eigenvectorUnitary : Matrix ι ι ℝ) l r * C l i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hexp i, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hswap1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Asymmetric trace inner-product positivity** (Section 4.4, line 445): the trace `(A * C).trace`
(equivalently `∑ i, ∑ l, A l i * C i l`) of a positive semidefinite matrix `A` against any square
matrix `C` satisfying `∀ x, 0 ≤ x ⬝ᵥ (C *ᵥ x)` is nonnegative, even when `C` is not symmetric. -/
theorem trace_mul_nonneg_of_posSemidef_of_quadForm_nonneg {A C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hC : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (C *ᵥ x)) :
    0 ≤ (A * C).trace := by
  classical
  rw [trace_mul_eq_sum_eigenvalues_quadForm hA.isHermitian]
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hA.eigenvalues_nonneg r) (hC _)

/-- **Proposition 4 (scalar feature form)**: if `Z` is positive semidefinite with unit column sums
(or more generally has nonnegative quadratic form and unit column sums), then
`0 ≤ dataDrivenTestFeature f Z`. -/
theorem dataDrivenTestFeature_nonneg_of_quadForm_nonneg {Z : Matrix ι ι ℝ}
    (hZ : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ (Z *ᵥ v)) (hcol : ∀ k, ∑ i, Z i k = 1) (f : ι → ℝ) :
    0 ≤ dataDrivenTestFeature f Z := by
  rw [dataDrivenTestFeature_eq_dotProduct]
  exact centeringMatrix_quadForm_nonneg_of_quadForm_nonneg hZ hcol f

/-- **Proposition 4 (scalar feature form for PSD `Z`)**: if `Z` is positive semidefinite with unit
column sums, then `0 ≤ dataDrivenTestFeature f Z`. -/
theorem dataDrivenTestFeature_nonneg {Z : Matrix ι ι ℝ}
    (hZ : Z.PosSemidef) (hcol : ∀ k, ∑ i, Z i k = 1) (f : ι → ℝ) :
    0 ≤ dataDrivenTestFeature f Z :=
  dataDrivenTestFeature_nonneg_of_quadForm_nonneg
    (fun v ↦ by simpa only [star_trivial] using hZ.dotProduct_mulVec_nonneg v) hcol f

/-- **Proposition 4 (vectorial feature form)**: if `Z` is positive semidefinite with unit column
sums, then `0 ≤ dataDrivenTestVecFeature f Z`. -/
theorem dataDrivenTestVecFeature_nonneg {m : ℕ} {Z : Matrix ι ι ℝ}
    (hZ : Z.PosSemidef) (hcol : ∀ k, ∑ i, Z i k = 1) (f : Fin m → ι → ℝ) :
    0 ≤ dataDrivenTestVecFeature f Z := by
  rw [dataDrivenTestVecFeature_def]
  exact Finset.sum_nonneg fun l _ ↦ dataDrivenTestFeature_nonneg hZ hcol (f l)

/-- **Proposition 4 (kernel CKDE form, asymmetric `Z` generality)**: if `Ka` is positive
semidefinite and `Z` has nonnegative quadratic form and unit column sums, then
`0 ≤ dataDrivenTestKernel Ka Z`. -/
theorem dataDrivenTestKernel_nonneg_of_quadForm_nonneg {Ka Z : Matrix ι ι ℝ}
    (hKa : Ka.PosSemidef) (hZ : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ (Z *ᵥ v)) (hcol : ∀ k, ∑ i, Z i k = 1) :
    0 ≤ dataDrivenTestKernel Ka Z := by
  rw [dataDrivenTestKernel_eq_trace]
  exact trace_mul_nonneg_of_posSemidef_of_quadForm_nonneg hKa
    (centeringMatrix_quadForm_nonneg_of_quadForm_nonneg hZ hcol)

/-- **Proposition 4 (kernel CKDE form for PSD `Z`)**: if `Ka` and `Z` are positive semidefinite and
`Z` has unit column sums, then `0 ≤ dataDrivenTestKernel Ka Z`. -/
theorem dataDrivenTestKernel_nonneg {Ka Z : Matrix ι ι ℝ}
    (hKa : Ka.PosSemidef) (hZ : Z.PosSemidef) (hcol : ∀ k, ∑ i, Z i k = 1) :
    0 ≤ dataDrivenTestKernel Ka Z :=
  dataDrivenTestKernel_nonneg_of_quadForm_nonneg hKa
    (fun v ↦ by simpa only [star_trivial] using hZ.dotProduct_mulVec_nonneg v) hcol

/-- **Proposition 4 (direct Sinkhorn kernel statement, Section 4.4)**: if the sample kernel
matrices `Ka` and `Kb` are positive semidefinite and `Kb` has strictly positive entries, then for
the symmetric Sinkhorn bistochastic matrix `Z = symmSinkhornMatrix` of `Kb`, both data-driven test
components `dataDrivenTestKernel Ka Z` and `dataDrivenTestFeature f Z` are nonnegative. -/
theorem dataDrivenTest_nonneg_symmSinkhornMatrix {Ka Kb : Matrix ι ι ℝ}
    (hKa : Ka.PosSemidef) (hKb : Kb.PosSemidef) (hKb_pos : ∀ i j, 0 < Kb i j) (f : ι → ℝ) :
    let Z := symmSinkhornMatrix hKb.isHermitian.isSymm.eq hKb_pos
    0 ≤ dataDrivenTestKernel Ka Z ∧ 0 ≤ dataDrivenTestFeature f Z := by
  intro Z
  have hZ_psd : Z.PosSemidef := symmSinkhornMatrix_posSemidef hKb hKb_pos
  have hZ_col : ∀ k, ∑ i, Z i k = 1 :=
    ((hasMarginals_def _ _ _).mp
      (symmSinkhornMatrix_hasMarginals hKb.isHermitian.isSymm.eq hKb_pos)).2
  exact ⟨dataDrivenTestKernel_nonneg hKa hZ_psd hZ_col,
    dataDrivenTestFeature_nonneg hZ_psd hZ_col f⟩

/-- **Proposition 4 (categorical factor specialization)**: for any categorical assignment
`z : ι → α` and positive semidefinite kernel `Ka`, both
`dataDrivenTestKernel Ka (categoricalMatrix z)` and `dataDrivenTestFeature f (categoricalMatrix z)`
are nonnegative. -/
theorem dataDrivenTest_nonneg_categoricalMatrix {α : Type*} [DecidableEq α]
    {Ka : Matrix ι ι ℝ} (hKa : Ka.PosSemidef) (z : ι → α) (f : ι → ℝ) :
    0 ≤ dataDrivenTestKernel Ka (categoricalMatrix z) ∧
      0 ≤ dataDrivenTestFeature f (categoricalMatrix z) := by
  have hcol : ∀ k, ∑ i, categoricalMatrix z i k = 1 :=
    ((hasMarginals_def _ _ _).mp (categoricalMatrix_hasMarginals z)).2
  exact ⟨dataDrivenTestKernel_nonneg hKa (categoricalMatrix_posSemidef z) hcol,
    dataDrivenTestFeature_nonneg (categoricalMatrix_posSemidef z) hcol f⟩

/-- **Vanishing characterization under positive definite `Z`**: if `Z` is positive definite with
unit column sums (such as `symmSinkhornMatrix` for a positive definite strictly positive kernel),
then `dataDrivenTestFeature f Z = 0` if and only if `f` is constant across all samples. -/
theorem dataDrivenTestFeature_eq_zero_iff_of_posDef {Z : Matrix ι ι ℝ}
    (hZ : Z.PosDef) (hcol : ∀ k, ∑ i, Z i k = 1) (f : ι → ℝ) :
    dataDrivenTestFeature f Z = 0 ↔ ∀ i j, f i = f j := by
  by_cases hι : Nonempty ι
  · rw [dataDrivenTestFeature_eq_dotProduct, dotProduct_centeringMatrix_mulVec_eq hcol f]
    set v : ι → ℝ := fun i ↦ f i - empiricalGlobalMean f
    constructor
    · intro h0
      have hv0 : v = 0 := by
        by_contra hne
        have hpos : 0 < v ⬝ᵥ (Z *ᵥ v) := by
          simpa only [star_trivial] using hZ.dotProduct_mulVec_pos hne
        exact hpos.ne' h0
      intro i j
      have hi : f i = empiricalGlobalMean f := sub_eq_zero.mp (congrFun hv0 i)
      have hj : f j = empiricalGlobalMean f := sub_eq_zero.mp (congrFun hv0 j)
      exact hi.trans hj.symm
    · intro hconst
      have hv0 : v = 0 := by
        funext i
        dsimp only [v, Pi.zero_apply]
        rw [empiricalGlobalMean_def]
        have hsum : ∑ j, f j = (Fintype.card ι : ℝ) * f i := by
          trans ∑ _j : ι, f i
          · exact Finset.sum_congr rfl fun j _ ↦ hconst j i
          · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [hsum, mul_div_cancel_left₀ _ hcard, sub_self]
      rw [hv0, mulVec_zero, zero_dotProduct]
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    simp [dataDrivenTestFeature_def]

/-- Empirical within-class mean `(∑_{k : z k = z i} f k) / |{k | z k = z i}|` of `f` on the
categorical class of sample `i`. -/
noncomputable def categoricalClassMean {α : Type*} [DecidableEq α] (f : ι → ℝ) (z : ι → α)
    (i : ι) : ℝ :=
  (∑ k ∈ Finset.univ.filter (fun k ↦ z k = z i), f k) /
    ((Finset.univ.filter fun k ↦ z k = z i).card : ℝ)

/-- Definitional unfolding of `categoricalClassMean`. -/
theorem categoricalClassMean_def {α : Type*} [DecidableEq α] (f : ι → ℝ) (z : ι → α) (i : ι) :
    categoricalClassMean f z i =
      (∑ k ∈ Finset.univ.filter (fun k ↦ z k = z i), f k) /
        ((Finset.univ.filter fun k ↦ z k = z i).card : ℝ) :=
  (rfl)

/-- Applying `categoricalMatrix z` to a vector `x` computes its within-class mean at each sample:
`(categoricalMatrix z *ᵥ x) i = categoricalClassMean x z i`. -/
@[simp]
theorem categoricalMatrix_mulVec_apply {α : Type*} [DecidableEq α] (z : ι → α) (x : ι → ℝ)
    (i : ι) :
    (categoricalMatrix z *ᵥ x) i = categoricalClassMean x z i := by
  rw [mulVec, dotProduct, categoricalClassMean_def]
  have hsum : (∑ k, categoricalMatrix z i k * x k) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ z k = z i),
        ((1 : ℝ) / ((Finset.univ.filter fun m ↦ z m = z i).card : ℝ)) * x k := by
    simp only [categoricalMatrix_apply]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : z k = z i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk.symm h,
        ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    · have hk' : z i ≠ z k := fun h ↦ hk h.symm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk',
        ite_eq_right_iff.mpr fun h ↦ absurd h hk, zero_mul]
  rw [hsum, ← Finset.mul_sum, one_div_mul_eq_div]

/-- **Between-class variance identity for categorical factors**: for any categorical assignment
`z : ι → α` on a nonempty sample set, `dataDrivenTestFeature f (categoricalMatrix z)` equals the
sum of squared deviations `∑ i, (categoricalClassMean f z i - empiricalGlobalMean f) ^ 2`. -/
theorem dataDrivenTestFeature_categoricalMatrix_eq_sum_sq [Nonempty ι] {α : Type*}
    [DecidableEq α] (f : ι → ℝ) (z : ι → α) :
    dataDrivenTestFeature f (categoricalMatrix z) =
      ∑ i, (categoricalClassMean f z i - empiricalGlobalMean f) ^ 2 := by
  set Z := categoricalMatrix z
  set v : ι → ℝ := fun i ↦ f i - empiricalGlobalMean f
  have hZmarg := (hasMarginals_def _ _ _).mp (categoricalMatrix_hasMarginals z)
  rw [dataDrivenTestFeature_eq_dotProduct, dotProduct_centeringMatrix_mulVec_eq hZmarg.2 f]
  have hidem : v ⬝ᵥ (Z *ᵥ v) = (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) := by
    calc
      v ⬝ᵥ (Z *ᵥ v) = v ⬝ᵥ ((Z * Z) *ᵥ v) := by rw [categoricalMatrix_mul_self]
      _ = v ⬝ᵥ (Zᵀ *ᵥ (Z *ᵥ v)) := by rw [← mulVec_mulVec, categoricalMatrix_transpose]
      _ = (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) := by rw [dotProduct_transpose_mulVec]
  rw [hidem, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hZv : (Z *ᵥ v) i = categoricalClassMean f z i - empiricalGlobalMean f := by
    have hconst : (Z *ᵥ fun _ : ι ↦ empiricalGlobalMean f) i = empiricalGlobalMean f := by
      rw [mulVec, dotProduct, ← Finset.sum_mul, hZmarg.1 i, one_mul]
    have hsub : v = f - fun _ : ι ↦ empiricalGlobalMean f := rfl
    rw [hsub, mulVec_sub, Pi.sub_apply, categoricalMatrix_mulVec_apply, hconst]
  rw [hZv, sq]

/-- **Vanishing characterization for categorical factors** (Section 4.2, lines 393–394): on a
nonempty sample set, `dataDrivenTestFeature f (categoricalMatrix z) = 0` if and only if the
empirical conditional mean `categoricalClassMean f z i` equals `empiricalGlobalMean f` (hence
agrees across all classes) for every sample `i`. -/
theorem dataDrivenTestFeature_categoricalMatrix_eq_zero_iff [Nonempty ι] {α : Type*}
    [DecidableEq α] (f : ι → ℝ) (z : ι → α) :
    dataDrivenTestFeature f (categoricalMatrix z) = 0 ↔
      ∀ i, categoricalClassMean f z i = empiricalGlobalMean f := by
  rw [dataDrivenTestFeature_categoricalMatrix_eq_sum_sq,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]

end PositivityAndEquality

/-! ### 5. Concrete non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete `3 × 3` symmetric strictly positive definite kernel matrix in `z`-space with
non-uniform row sums (`5`, `4`, `5`), ensuring its symmetric Sinkhorn scaling `D` is genuinely
non-scalar. -/
private def witnessKb : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦
    if i = j then (if i = (1 : Fin 3) then 2 else 3) else 1

/-- Concrete `3 × 3` symmetric positive definite kernel matrix in `y`-space. -/
private def witnessKa : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j ↦
    if i = j then 3 else 1

/-- Helper: a `3 × 3` matrix with diagonal entries `≥ 2` and off-diagonal entries equal to `1` is
positive definite. -/
private lemma posDef_fin3_of_diag_ge_two {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hdiag : ∀ i, 2 ≤ M i i) (hoff : ∀ i j, i ≠ j → M i j = 1) :
    M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [isHermitian_iff_isSymm]
    ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · rw [transpose_apply, hoff j i (Ne.symm hij), hoff i j hij]
  · simp only [star_trivial, dot_mulVec_eq_sum_sum, Fin.sum_univ_three]
    rw [hoff 0 1 (by decide), hoff 0 2 (by decide), hoff 1 0 (by decide),
      hoff 1 2 (by decide), hoff 2 0 (by decide), hoff 2 1 (by decide)]
    have h012 : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h
      push Not at h
      refine hx ?_
      ext i
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    have hge :
        (M 0 0 - 1) * x 0 ^ 2 + (M 1 1 - 1) * x 1 ^ 2 + (M 2 2 - 1) * x 2 ^ 2 +
            (x 0 + x 1 + x 2) ^ 2 =
          x 0 * M 0 0 * x 0 + x 1 * 1 * x 0 + x 2 * 1 * x 0 +
            (x 0 * 1 * x 1 + x 1 * M 1 1 * x 1 + x 2 * 1 * x 1) +
            (x 0 * 1 * x 2 + x 1 * 1 * x 2 + x 2 * M 2 2 * x 2) := by
      ring
    rw [← hge]
    have hd0 : 1 ≤ M 0 0 - 1 := by linarith [hdiag 0]
    have hd1 : 1 ≤ M 1 1 - 1 := by linarith [hdiag 1]
    have hd2 : 1 ≤ M 2 2 - 1 := by linarith [hdiag 2]
    have hsq0 : x 0 ^ 2 ≤ (M 0 0 - 1) * x 0 ^ 2 := by nlinarith [sq_nonneg (x 0)]
    have hsq1 : x 1 ^ 2 ≤ (M 1 1 - 1) * x 1 ^ 2 := by nlinarith [sq_nonneg (x 1)]
    have hsq2 : x 2 ^ 2 ≤ (M 2 2 - 1) * x 2 ^ 2 := by nlinarith [sq_nonneg (x 2)]
    rcases h012 with h0 | h1 | h2
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      linarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 0 + x 1 + x 2)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      linarith [sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 0 + x 1 + x 2)]
    · have : 0 < x 2 ^ 2 := sq_pos_of_ne_zero h2
      linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1 + x 2)]

private lemma witnessKb_posDef : witnessKb.PosDef := by
  refine posDef_fin3_of_diag_ge_two (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i <;> norm_num [witnessKb]
  · simp [witnessKb, hij]

private lemma witnessKb_pos (i j : Fin 3) : 0 < witnessKb i j := by
  fin_cases i <;> fin_cases j <;> norm_num [witnessKb]

private lemma witnessKa_posDef : witnessKa.PosDef := by
  refine posDef_fin3_of_diag_ge_two (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i <;> norm_num [witnessKa]
  · simp [witnessKa, hij]

/-- Non-vacuity witness on `Fin 3`: there exist symmetric positive definite kernels `Ka, Kb` with
strictly positive `Kb` whose Sinkhorn diagonal scaling `d` is genuinely non-constant (`d 0 ≠ d 1`),
such that `Z = symmSinkhornMatrix` is symmetric positive definite and bistochastic,
`0 < dataDrivenTestKernel Ka Z`, `0 < dataDrivenTestFeature ![1, 0, -1] Z`, and
`dataDrivenTestFeature (fun _ ↦ 2) Z = 0`. -/
theorem nonvacuity_symmSinkhorn_and_positivity_witness :
    ∃ (Ka Kb : Matrix (Fin 3) (Fin 3) ℝ) (hKb_pd : Kb.PosDef) (hKb_pos : ∀ i j, 0 < Kb i j),
      let hsymm := hKb_pd.isHermitian.isSymm.eq
      let Z := symmSinkhornMatrix hsymm hKb_pos
      let d := symmSinkhornDiag hsymm hKb_pos
      Ka.PosDef ∧
      Z.PosDef ∧
      HasMarginals Z (fun _ ↦ 1) (fun _ ↦ 1) ∧
      d 0 ≠ d 1 ∧
      0 < dataDrivenTestKernel Ka Z ∧
      0 < dataDrivenTestFeature ![1, 0, -1] Z ∧
      dataDrivenTestFeature (fun _ ↦ 2) Z = 0 := by
  refine ⟨witnessKa, witnessKb, witnessKb_posDef, witnessKb_pos, ?_⟩
  set hsymm := witnessKb_posDef.isHermitian.isSymm.eq
  set Z := symmSinkhornMatrix hsymm witnessKb_pos
  set d := symmSinkhornDiag hsymm witnessKb_pos
  have hZ_pd : Z.PosDef := symmSinkhornMatrix_posDef witnessKb_posDef witnessKb_pos
  have hZ_marg : HasMarginals Z (fun _ ↦ 1) (fun _ ↦ 1) :=
    symmSinkhornMatrix_hasMarginals hsymm witnessKb_pos
  have hZ_rc := (hasMarginals_def _ _ _).mp hZ_marg
  have hd_ne : d 0 ≠ d 1 := by
    intro hd01
    have hscale : ∀ i j, Z i j = d i * witnessKb i j * d j :=
      (isDiagonalScaling_def Z witnessKb d d).mp
        (symmSinkhornMatrix_isDiagonalScaling hsymm witnessKb_pos)
    have hr0 := hZ_rc.1 0
    have hr1 := hZ_rc.1 1
    rw [Fin.sum_univ_three, hscale 0 0, hscale 0 1, hscale 0 2] at hr0
    rw [Fin.sum_univ_three, hscale 1 0, hscale 1 1, hscale 1 2] at hr1
    simp only [witnessKb, of_apply] at hr0 hr1
    norm_num at hr0 hr1
    rw [hd01] at hr0 hr1
    have hd1_pos : 0 < d 1 := symmSinkhornDiag_pos hsymm witnessKb_pos 1
    have hdiff : d 1 * d 1 = 0 := by linarith
    exact (mul_pos hd1_pos hd1_pos).ne' hdiff
  have hf_pos : 0 < dataDrivenTestFeature ![1, 0, -1] Z := by
    have hnonneg : 0 ≤ dataDrivenTestFeature ![1, 0, -1] Z :=
      dataDrivenTestFeature_nonneg hZ_pd.posSemidef hZ_rc.2 ![1, 0, -1]
    have hne0 : dataDrivenTestFeature ![1, 0, -1] Z ≠ 0 := by
      rw [ne_eq, dataDrivenTestFeature_eq_zero_iff_of_posDef hZ_pd hZ_rc.2]
      intro hconst
      have h01 := hconst 0 1
      norm_num at h01
    exact lt_of_le_of_ne hnonneg (Ne.symm hne0)
  have hconst_zero : dataDrivenTestFeature (fun _ ↦ (2 : ℝ)) Z = 0 :=
    (dataDrivenTestFeature_eq_zero_iff_of_posDef hZ_pd hZ_rc.2 _).mpr fun _ _ ↦ rfl
  have hkern_pos : 0 < dataDrivenTestKernel witnessKa Z := by
    rw [dataDrivenTestKernel_eq_trace, trace_mul_comm]
    have hC_psd : (centeringMatrix Z).PosSemidef :=
      centeringMatrix_posSemidef hZ_pd.posSemidef hZ_rc.2
    have hCherm := hC_psd.isHermitian
    rw [trace_mul_eq_sum_eigenvalues_quadForm hCherm]
    have hC_ne : centeringMatrix Z ≠ 0 := by
      intro hC0
      have hquad0 : dataDrivenTestFeature ![1, 0, -1] Z = 0 := by
        rw [dataDrivenTestFeature_eq_dotProduct, hC0, zero_mulVec, dotProduct_zero]
      exact hf_pos.ne' hquad0
    have heig_ne : hCherm.eigenvalues ≠ 0 :=
      hCherm.eigenvalues_eq_zero_iff.not.mpr hC_ne
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp heig_ne
    have hr₀_pos : 0 < hCherm.eigenvalues r₀ :=
      lt_of_le_of_ne (hC_psd.eigenvalues_nonneg r₀) (Ne.symm hr₀)
    have hur₀_ne : (fun i ↦ (hCherm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) i r₀) ≠ 0 := by
      have hcol_eq : (fun i ↦ (hCherm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) i r₀) =
          ⇑(hCherm.eigenvectorBasis r₀) := by
        ext i
        exact hCherm.eigenvectorUnitary_apply i r₀
      rw [hcol_eq]
      exact (WithLp.ofLp_eq_zero 2).ne.2 (hCherm.eigenvectorBasis.orthonormal.ne_zero r₀)
    have hquad_pos :
        0 < (fun i ↦ (hCherm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) i r₀) ⬝ᵥ
          (witnessKa *ᵥ fun j ↦ (hCherm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) j r₀) := by
      simpa only [star_trivial] using witnessKa_posDef.dotProduct_mulVec_pos hur₀_ne
    refine Finset.sum_pos' (fun r _ ↦ mul_nonneg (hC_psd.eigenvalues_nonneg r) ?_)
      ⟨r₀, Finset.mem_univ r₀, mul_pos hr₀_pos hquad_pos⟩
    simpa only [star_trivial] using witnessKa_posDef.posSemidef.dotProduct_mulVec_nonneg _
  exact ⟨witnessKa_posDef, hZ_pd, hZ_marg, hd_ne, hkern_pos, hf_pos, hconst_zero⟩

/-- Non-vacuity witness for `categoricalMatrix` on `Fin 3` with uneven classes
`![true, true, false]`: a non-constant feature `![0, 2, 1]` whose within-class means match
(`(0 + 2)/2 = 1 = 1/1`) has `dataDrivenTestFeature = 0`, whereas `![0, 0, 3]` has strictly positive
between-class variance `6`. -/
theorem nonvacuity_categoricalMatrix_witness :
    let z : Fin 3 → Bool := ![true, true, false]
    dataDrivenTestFeature ![0, 2, 1] (categoricalMatrix z) = 0 ∧
      (![0, 2, 1] : Fin 3 → ℝ) 0 ≠ (![0, 2, 1] : Fin 3 → ℝ) 1 ∧
      dataDrivenTestFeature ![0, 0, 3] (categoricalMatrix z) = 6 := by
  intro z
  have hf_true : (Finset.univ.filter fun k : Fin 3 ↦ z k = true) = {0, 1} := by decide
  have hf_false : (Finset.univ.filter fun k : Fin 3 ↦ z k = false) = {2} := by decide
  have hz0 : z 0 = true := rfl
  have hz1 : z 1 = true := rfl
  have hz2 : z 2 = false := rfl
  have h1 : dataDrivenTestFeature ![0, 2, 1] (categoricalMatrix z) = 0 := by
    rw [dataDrivenTestFeature_categoricalMatrix_eq_zero_iff]
    have hg1 : empiricalGlobalMean (![0, 2, 1] : Fin 3 → ℝ) = 1 := by
      rw [empiricalGlobalMean_def, Fin.sum_univ_three]
      norm_num
    rw [hg1]
    intro i
    fin_cases i
    · change categoricalClassMean ![0, 2, 1] z 0 = 1
      rw [categoricalClassMean_def, hz0, hf_true]
      norm_num
    · change categoricalClassMean ![0, 2, 1] z 1 = 1
      rw [categoricalClassMean_def, hz1, hf_true]
      norm_num
    · change categoricalClassMean ![0, 2, 1] z 2 = 1
      rw [categoricalClassMean_def, hz2, hf_false]
      norm_num
  have h2 : (![0, 2, 1] : Fin 3 → ℝ) 0 ≠ (![0, 2, 1] : Fin 3 → ℝ) 1 := by norm_num
  have h3 : dataDrivenTestFeature ![0, 0, 3] (categoricalMatrix z) = 6 := by
    rw [dataDrivenTestFeature_categoricalMatrix_eq_sum_sq, Fin.sum_univ_three]
    have hm0 : categoricalClassMean ![0, 0, 3] z 0 = 0 := by
      rw [categoricalClassMean_def, hz0, hf_true]
      norm_num
    have hm1 : categoricalClassMean ![0, 0, 3] z 1 = 0 := by
      rw [categoricalClassMean_def, hz1, hf_true]
      norm_num
    have hm2 : categoricalClassMean ![0, 0, 3] z 2 = 3 := by
      rw [categoricalClassMean_def, hz2, hf_false]
      norm_num
    have hg : empiricalGlobalMean (![0, 0, 3] : Fin 3 → ℝ) = 1 := by
      rw [empiricalGlobalMean_def, Fin.sum_univ_three]
      norm_num
    rw [hm0, hm1, hm2, hg]
    norm_num
  exact ⟨h1, h2, h3⟩

end NonVacuityWitnesses

end Papers.arxiv_2104_14329

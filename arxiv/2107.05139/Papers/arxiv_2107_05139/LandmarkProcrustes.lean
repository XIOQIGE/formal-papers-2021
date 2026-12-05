module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koshiro Yamaguchi, Hiromi Yasuda, Kosei
   Tsujikawa, Takahiro Kunimine, and Jinkyu Yang, "Graph-theoretic estimation of reconfigurability
   in origami-based metamaterials", arXiv:2107.05139 (v1), https://arxiv.org/abs/2107.05139.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2107_05139.TessellationGraph
public import Papers.arxiv_2107_05139.ProcrustesShape

/-!
# Cross-Sectional Tessellation Landmarks and Procrustes Shape Matching

Formalizes 2D cross-sectional cell-center landmark sampling, normalized orthogonal Procrustes shape
resemblance distance, and concrete `3 × 3` `OT+` / `Defect` tessellation benchmarks (including
proper-rotation vs. reflection separation) for Tachi–Miura Polyhedron (TMP) origami metamaterials
from Koshiro Yamaguchi, Hiromi Yasuda, Kosei Tsujikawa, Takahiro Kunimine, and Jinkyu Yang,
*Graph-theoretic estimation of reconfigurability in origami-based metamaterials*
(`arXiv:2107.05139v1`, `main.tex` Section 3.2 and companion
Supplementary Materials `si.tex` Sections 1.3–1.4, Figures S5–S6).

## Main declarations

- `Papers.arxiv_2107_05139.tessCellCenter2D`, `Papers.arxiv_2107_05139.IsPerimetralNonFlat`,
  `Papers.arxiv_2107_05139.tessLandmarkMatrix`,
  `Papers.arxiv_2107_05139.procrustesShapeDistance`,
  `Papers.arxiv_2107_05139.isLeast_procrustesShapeDistance`,
  `Papers.arxiv_2107_05139.procrustesShapeDistance_nonneg`,
  `Papers.arxiv_2107_05139.procrustesShapeDistance_self`,
  `Papers.arxiv_2107_05139.procrustesShapeDistance_comm`,
  `Papers.arxiv_2107_05139.procrustesShapeDistance_smul_add_constCols_right`,
  `Papers.arxiv_2107_05139.procrustesShapeDistance_orthogonal_smul_add_constCols`,
  `Papers.arxiv_2107_05139.otPlusFlatBenchmark3x3`,
  `Papers.arxiv_2107_05139.otPlusFlatBenchmark3x3_mem_validConfigs`,
  `Papers.arxiv_2107_05139.isDistMatrixValid_otPlusFlatBenchmark3x3`,
  `Papers.arxiv_2107_05139.benchmarkSamplePts`,
  `Papers.arxiv_2107_05139.isPerimetralNonFlat_benchmarkSamplePts`,
  `Papers.arxiv_2107_05139.centerLandmarks_benchmark_ne_zero`,
  `Papers.arxiv_2107_05139.norm_normalizeLandmarks_benchmark`,
  `Papers.arxiv_2107_05139.rot90Matrix`, `Papers.arxiv_2107_05139.isProperRotation_rot90Matrix`,
  `Papers.arxiv_2107_05139.procrustesShapeDistance_benchmark_similarity_eq_zero`,
  `Papers.arxiv_2107_05139.benchmarkLandmarkA`, `Papers.arxiv_2107_05139.benchmarkLandmarkB`,
  `Papers.arxiv_2107_05139.det_benchmarkLandmarkA_mul_transpose_lt_zero`,
  `Papers.arxiv_2107_05139.procrustesShapeDistance_benchmarkLandmark_eq_zero`,
  `Papers.arxiv_2107_05139.norm_mul_benchmarkLandmark_sub_pos_of_isProperRotation`.

## Source correspondence

- `main.tex` Section 3.2 (line 175, citing Supplementary Note C)
  and companion Supplementary Materials `si.tex` Sections 1.3–1.4
  (lines 77–98, Figures S5–S6): `tessCellCenter2D`, `IsPerimetralNonFlat`, `tessLandmarkMatrix`,
  `procrustesShapeDistance`, `otPlusFlatBenchmark3x3`,
  `procrustesShapeDistance_benchmark_similarity_eq_zero`,
  `norm_mul_benchmarkLandmark_sub_pos_of_isProperRotation`.

## Formalization Notes

None (see `ProcrustesShape.lean` for the $O(2)$ vs. $SO(2)$ Procrustes sign condition on
`si.tex` Section 1.4).
-/

@[expose] public section

namespace Papers.arxiv_2107_05139

open scoped Finset Matrix Matrix.Norms.Frobenius

/-! ### 4. 2D Cross-Sectional Cell-Center Landmarks and Procrustes Bridge -/

/-- 2D cross-sectional geometric center of unit cell `(x, y)` in an `X × Y` TMP tessellation under
its canonical Euclidean placement. -/
noncomputable def tessCellCenter2D (P : TMPParams) {X Y : ℕ} (cfg : TessConfig X Y)
    (x : Fin X) (y : Fin Y) : EuclideanSpace ℝ (Fin 2) :=
  cellCenter2D P (canonicalPlacement P cfg x y) (cfg x y)

/-- Definitional expansion of `Papers.arxiv_2107_05139.tessCellCenter2D`. -/
theorem tessCellCenter2D_def (P : TMPParams) {X Y : ℕ} (cfg : TessConfig X Y)
    (x : Fin X) (y : Fin Y) :
    tessCellCenter2D P cfg x y = cellCenter2D P (canonicalPlacement P cfg x y) (cfg x y) := rfl

/-- A cell `(x, y)` in `cfg : TessConfig X Y` is a **perimetral non-flat** landmark candidate if it
is non-defect (`cfg x y ≠ .defect`) and lies either on the outer grid boundary or within Chebyshev
distance `1` of a flat `defect` cell. -/
def IsPerimetralNonFlat {X Y : ℕ} (cfg : TessConfig X Y) (x : Fin X) (y : Fin Y) : Prop :=
  cfg x y ≠ .defect ∧
    ((x : ℕ) = 0 ∨ (x : ℕ) + 1 = X ∨ (y : ℕ) = 0 ∨ (y : ℕ) + 1 = Y ∨
      ∃ (x' : Fin X) (y' : Fin Y),
        (((x : ℕ) - (x' : ℕ) ≤ 1 ∧ (x' : ℕ) - (x : ℕ) ≤ 1) ∧
          ((y : ℕ) - (y' : ℕ) ≤ 1 ∧ (y' : ℕ) - (y : ℕ) ≤ 1)) ∧
        cfg x' y' = .defect)

/-- Unfolding iff for `Papers.arxiv_2107_05139.IsPerimetralNonFlat`. -/
theorem isPerimetralNonFlat_iff {X Y : ℕ} (cfg : TessConfig X Y) (x : Fin X) (y : Fin Y) :
    IsPerimetralNonFlat cfg x y ↔
      cfg x y ≠ .defect ∧
        ((x : ℕ) = 0 ∨ (x : ℕ) + 1 = X ∨ (y : ℕ) = 0 ∨ (y : ℕ) + 1 = Y ∨
          ∃ (x' : Fin X) (y' : Fin Y),
            (((x : ℕ) - (x' : ℕ) ≤ 1 ∧ (x' : ℕ) - (x : ℕ) ≤ 1) ∧
              ((y : ℕ) - (y' : ℕ) ≤ 1 ∧ (y' : ℕ) - (y : ℕ) ≤ 1)) ∧
            cfg x' y' = .defect) := Iff.rfl

/-- Computable decidability of `IsPerimetralNonFlat`. -/
instance instDecidableIsPerimetralNonFlat {X Y : ℕ} (cfg : TessConfig X Y) (x : Fin X)
    (y : Fin Y) : Decidable (IsPerimetralNonFlat cfg x y) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `2 × m` landmark matrix whose `j`-th column is the 2D cross-sectional center of sampled cell
`pts j` in `cfg`. -/
noncomputable def tessLandmarkMatrix (P : TMPParams) {X Y m : ℕ} (cfg : TessConfig X Y)
    (pts : Fin m → Fin X × Fin Y) : Matrix (Fin 2) (Fin m) ℝ :=
  Matrix.of fun i j ↦ tessCellCenter2D P cfg (pts j).1 (pts j).2 i

/-- Definitional expansion of `Papers.arxiv_2107_05139.tessLandmarkMatrix`. -/
theorem tessLandmarkMatrix_def (P : TMPParams) {X Y m : ℕ} (cfg : TessConfig X Y)
    (pts : Fin m → Fin X × Fin Y) :
    tessLandmarkMatrix P cfg pts =
      Matrix.of fun i j ↦ tessCellCenter2D P cfg (pts j).1 (pts j).2 i := rfl

@[simp, grind =]
theorem tessLandmarkMatrix_apply (P : TMPParams) {X Y m : ℕ} (cfg : TessConfig X Y)
    (pts : Fin m → Fin X × Fin Y) (i : Fin 2) (j : Fin m) :
    tessLandmarkMatrix P cfg pts i j = tessCellCenter2D P cfg (pts j).1 (pts j).2 i := rfl

section ProcrustesDistance

variable {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m]

/-- Normalized orthogonal Procrustes shape-resemblance distance between two landmark matrices
`A, B : Matrix d m ℝ`, obtained by centering and Frobenius-normalizing both datasets and taking the
exact `O(d)` Procrustes minimum. -/
noncomputable def procrustesShapeDistance (A B : Matrix d m ℝ) : ℝ :=
  Real.sqrt (‖normalizeLandmarks A‖ ^ 2 + ‖normalizeLandmarks B‖ ^ 2 -
    2 * Matrix.nuclearNorm (normalizeLandmarks A * (normalizeLandmarks B)ᵀ))

/-- Definitional expansion of `Papers.arxiv_2107_05139.procrustesShapeDistance`. -/
theorem procrustesShapeDistance_def (A B : Matrix d m ℝ) :
    procrustesShapeDistance A B =
      Real.sqrt (‖normalizeLandmarks A‖ ^ 2 + ‖normalizeLandmarks B‖ ^ 2 -
        2 * Matrix.nuclearNorm (normalizeLandmarks A * (normalizeLandmarks B)ᵀ)) := rfl

/-- `procrustesShapeDistance A B` is the minimum of
`‖Ω * normalizeLandmarks A - normalizeLandmarks B‖` over all orthogonal matrices
`Ω : Matrix d d ℝ` (`Ωᵀ * Ω = 1`). -/
theorem isLeast_procrustesShapeDistance (A B : Matrix d m ℝ) :
    IsLeast
      ((fun Ω ↦ ‖Ω * normalizeLandmarks A - normalizeLandmarks B‖) ''
        {Ω : Matrix d d ℝ | Ωᵀ * Ω = 1})
      (procrustesShapeDistance A B) :=
  isLeast_left_procrustes_orthogonal (normalizeLandmarks A) (normalizeLandmarks B)

/-- Nonnegativity of `procrustesShapeDistance`. -/
theorem procrustesShapeDistance_nonneg (A B : Matrix d m ℝ) :
    0 ≤ procrustesShapeDistance A B :=
  Real.sqrt_nonneg _

/-- Zero self-distance: `procrustesShapeDistance A A = 0` for every landmark matrix `A`. -/
@[simp]
theorem procrustesShapeDistance_self (A : Matrix d m ℝ) :
    procrustesShapeDistance A A = 0 := by
  have hle : procrustesShapeDistance A A ≤ 0 := by
    have hbd := (isLeast_procrustesShapeDistance A A).2
      ⟨(1 : Matrix d d ℝ), by simp, rfl⟩
    simpa using hbd
  exact le_antisymm hle (procrustesShapeDistance_nonneg A A)

/-- Symmetry of `procrustesShapeDistance`. -/
theorem procrustesShapeDistance_comm (A B : Matrix d m ℝ) :
    procrustesShapeDistance A B = procrustesShapeDistance B A := by
  rw [procrustesShapeDistance_def, procrustesShapeDistance_def,
    add_comm (‖normalizeLandmarks A‖ ^ 2) (‖normalizeLandmarks B‖ ^ 2),
    show normalizeLandmarks B * (normalizeLandmarks A)ᵀ =
      (normalizeLandmarks A * (normalizeLandmarks B)ᵀ)ᵀ by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose],
    Matrix.nuclearNorm_transpose]

/-- Invariance of `procrustesShapeDistance` under positive uniform scaling and translation of the
target landmark matrix `B`. -/
theorem procrustesShapeDistance_smul_add_constCols_right [Nonempty m] {c : ℝ} (hc : 0 < c)
    (A B : Matrix d m ℝ) (t : d → ℝ) :
    procrustesShapeDistance A (c • B + Matrix.of fun i _ ↦ t i) = procrustesShapeDistance A B := by
  rw [procrustesShapeDistance_def, normalizeLandmarks_smul_add_constCols hc B t,
    ← procrustesShapeDistance_def]

private lemma normalizeLandmarks_orthogonal_mul {Q : Matrix d d ℝ} (hQ : Qᵀ * Q = 1)
    (A : Matrix d m ℝ) :
    normalizeLandmarks (Q * A) = Q * normalizeLandmarks A := by
  rw [normalizeLandmarks_def, centerLandmarks_mul, frobenius_norm_orthogonal_mul hQ,
    ← Matrix.mul_smul, ← normalizeLandmarks_def]

/-- Exact zero `procrustesShapeDistance` between any landmark matrix `A` and an orthogonally
transformed, positively scaled, and translated copy `c • (Q * A) + constCols t`. -/
theorem procrustesShapeDistance_orthogonal_smul_add_constCols [Nonempty m] {c : ℝ} (hc : 0 < c)
    {Q : Matrix d d ℝ} (hQ : Qᵀ * Q = 1) (A : Matrix d m ℝ) (t : d → ℝ) :
    procrustesShapeDistance A (c • (Q * A) + Matrix.of fun i _ ↦ t i) = 0 := by
  rw [procrustesShapeDistance_smul_add_constCols_right hc A (Q * A) t]
  have hle : procrustesShapeDistance A (Q * A) ≤ 0 := by
    have hbd := (isLeast_procrustesShapeDistance A (Q * A)).2 ⟨Q, hQ, rfl⟩
    dsimp only at hbd
    rwa [normalizeLandmarks_orthogonal_mul hQ A, sub_self, norm_zero] at hbd
  exact le_antisymm hle (procrustesShapeDistance_nonneg A (Q * A))

end ProcrustesDistance

/-! ### 5. Concrete `3 × 3` `OT+` / `Defect` Intended-Domain Benchmark -/

/-- Concrete `3 × 3` heterogeneous configuration consisting of six `otPlus` cells in rows `0, 1`
and three flat `defect` cells in top row `2` (crease bits `g = ![true, true, false]` and
`b = ![false, false, false, false, false]`). -/
def otPlusFlatBenchmark3x3 : TessConfig 3 3 :=
  fun _ y ↦ if y = 2 then .defect else .otPlus

/-- Definitional expansion of `Papers.arxiv_2107_05139.otPlusFlatBenchmark3x3`. -/
theorem otPlusFlatBenchmark3x3_def (x y : Fin 3) :
    otPlusFlatBenchmark3x3 x y = if y = 2 then .defect else .otPlus := rfl

private lemma isCreaseConsistent_otPlusFlatBenchmark3x3 :
    IsCreaseConsistent otPlusFlatBenchmark3x3 := by
  have hblue : ∀ x y : Fin 3, (otPlusFlatBenchmark3x3 x y).blueOpen = false := by
    intro x y
    rw [otPlusFlatBenchmark3x3_def]
    split_ifs <;> rfl
  exact ⟨fun _ _ _ ↦ rfl, fun x₁ x₂ y₁ y₂ _ ↦ by rw [hblue, hblue]⟩

/-- `otPlusFlatBenchmark3x3` belongs to `validConfigs P 3 3` for every `P : TMPParams`. -/
theorem otPlusFlatBenchmark3x3_mem_validConfigs (P : TMPParams) :
    otPlusFlatBenchmark3x3 ∈ validConfigs P 3 3 := by
  rw [mem_validConfigs_iff, isFaceBoundaryValid_iff_isCreaseConsistent]
  exact isCreaseConsistent_otPlusFlatBenchmark3x3

/-- `otPlusFlatBenchmark3x3` satisfies the Euclidean midpoint distance-matrix criterion
`IsDistMatrixValid P` for every `P : TMPParams`. -/
theorem isDistMatrixValid_otPlusFlatBenchmark3x3 (P : TMPParams) :
    IsDistMatrixValid P otPlusFlatBenchmark3x3 :=
  ((isFaceBoundaryValid_iff_isCreaseConsistent P otPlusFlatBenchmark3x3).mpr
    isCreaseConsistent_otPlusFlatBenchmark3x3).isDistMatrixValid

/-- Three sampled perimetral non-flat cell coordinates `![(0, 0), (2, 0), (0, 1)]` on `3 × 3`. -/
def benchmarkSamplePts : Fin 3 → Fin 3 × Fin 3 :=
  ![(0, 0), (2, 0), (0, 1)]

/-- Every cell sampled by `benchmarkSamplePts` satisfies `IsPerimetralNonFlat` in
`otPlusFlatBenchmark3x3`. -/
theorem isPerimetralNonFlat_benchmarkSamplePts (j : Fin 3) :
    IsPerimetralNonFlat otPlusFlatBenchmark3x3
      (benchmarkSamplePts j).1 (benchmarkSamplePts j).2 := by
  fin_cases j
  · exact ⟨by decide, Or.inl rfl⟩
  · exact ⟨by decide, Or.inr (Or.inl rfl)⟩
  · exact ⟨by decide, Or.inl rfl⟩

private lemma canonicalPlacement_eq_sum (P : TMPParams) {X Y : ℕ} (cfg : TessConfig X Y)
    (x : Fin X) (y : Fin Y) :
    canonicalPlacement P cfg x y =
      (∑ i : Fin (x : ℕ),
        (horizVec P +
          blueVec P (cfg ⟨i.1, Nat.lt_trans i.isLt x.isLt⟩
            ⟨0, Nat.zero_lt_of_lt y.isLt⟩).blueOpen)) +
      (∑ j : Fin (y : ℕ),
        (greenVec P (cfg x ⟨j.1, Nat.lt_trans j.isLt y.isLt⟩).greenOpen +
          blueVec P (cfg x ⟨j.1, Nat.lt_trans j.isLt y.isLt⟩).blueOpen)) := rfl

private lemma canonicalPlacement_benchmark_zero_zero (P : TMPParams) :
    canonicalPlacement P otPlusFlatBenchmark3x3 0 0 = 0 := by
  rw [canonicalPlacement_eq_sum]
  change (∑ i : Fin 0, _) + (∑ j : Fin 0, _) = 0
  simp

private lemma canonicalPlacement_benchmark_two_zero (P : TMPParams) :
    canonicalPlacement P otPlusFlatBenchmark3x3 2 0 =
      (horizVec P + blueVec P false) + (horizVec P + blueVec P false) := by
  rw [canonicalPlacement_eq_sum]
  change (∑ i : Fin 2,
      (horizVec P +
        blueVec P (otPlusFlatBenchmark3x3 ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩ 0).blueOpen)) +
    (∑ j : Fin 0, _) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_zero, add_zero]
  rfl

/-- The centered landmark matrix of `otPlusFlatBenchmark3x3` at `benchmarkSamplePts` is nonzero for
every `P : TMPParams` (and in particular for `standardTMPParams`). -/
theorem centerLandmarks_benchmark_ne_zero (P : TMPParams) :
    centerLandmarks (tessLandmarkMatrix P otPlusFlatBenchmark3x3 benchmarkSamplePts) ≠ 0 := by
  intro hzero
  have h0 := congrFun (congrFun hzero 0) 0
  have h1 := congrFun (congrFun hzero 0) 1
  simp only [centerLandmarks_apply, Matrix.zero_apply] at h0 h1
  have heq : tessLandmarkMatrix P otPlusFlatBenchmark3x3 benchmarkSamplePts 0 1 -
      tessLandmarkMatrix P otPlusFlatBenchmark3x3 benchmarkSamplePts 0 0 = 0 := by linarith
  have hdiff : tessLandmarkMatrix P otPlusFlatBenchmark3x3 benchmarkSamplePts 0 1 -
      tessLandmarkMatrix P otPlusFlatBenchmark3x3 benchmarkSamplePts 0 0 =
        2 * (P.m - P.l) := by
    simp only [tessLandmarkMatrix_apply, benchmarkSamplePts, Matrix.cons_val_zero,
      Matrix.cons_val_one, tessCellCenter2D_def, cellCenter2D_def,
      canonicalPlacement_benchmark_zero_zero, canonicalPlacement_benchmark_two_zero]
    have hc0 : otPlusFlatBenchmark3x3 0 0 = .otPlus := rfl
    have hc2 : otPlusFlatBenchmark3x3 2 0 = .otPlus := rfl
    rw [hc0, hc2]
    simp only [PiLp.add_apply, PiLp.zero_apply, horizVec_zero, blueVec_zero, Bool.false_eq_true,
      ↓reduceIte]
    ring
  linarith [P.m_sub_l_pos]

/-- Under `standardTMPParams`, the normalized landmark matrix of `otPlusFlatBenchmark3x3` at
`benchmarkSamplePts` has exact unit Frobenius norm. -/
theorem norm_normalizeLandmarks_benchmark :
    ‖normalizeLandmarks
      (tessLandmarkMatrix standardTMPParams otPlusFlatBenchmark3x3 benchmarkSamplePts)‖ = 1 :=
  norm_normalizeLandmarks_eq_one (centerLandmarks_benchmark_ne_zero standardTMPParams)

/-- Counterclockwise 90-degree proper planar rotation matrix in `SO(2)`. -/
def rot90Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -1
    | 1, 0 => 1
    | 1, 1 => 0

/-- `rot90Matrix` is a proper 2D rotation (`rot90Matrix ∈ SO(2)`). -/
theorem isProperRotation_rot90Matrix : IsProperRotation rot90Matrix := by
  rw [isProperRotation_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot90Matrix, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.det_fin_two]
    norm_num [rot90Matrix]

/-- Exact zero Procrustes shape distance between the `otPlusFlatBenchmark3x3` landmark matrix and a
properly rotated (`rot90Matrix`), scaled, and translated target shape. -/
theorem procrustesShapeDistance_benchmark_similarity_eq_zero :
    let M := tessLandmarkMatrix standardTMPParams otPlusFlatBenchmark3x3 benchmarkSamplePts
    procrustesShapeDistance M
      ((2 : ℝ) • (rot90Matrix * M) + Matrix.of fun i _ ↦ (![5, -3] : Fin 2 → ℝ) i) = 0 :=
  procrustesShapeDistance_orthogonal_smul_add_constCols (by norm_num : (0 : ℝ) < 2)
    isProperRotation_rot90Matrix.1 _ _

/-- Concrete `3 × 3` TMP tessellation landmark matrix sampled at `benchmarkSamplePts` under
`standardTMPParams`. -/
noncomputable def benchmarkLandmarkA : Matrix (Fin 2) (Fin 3) ℝ :=
  tessLandmarkMatrix standardTMPParams otPlusFlatBenchmark3x3 benchmarkSamplePts

/-- Mirror-reflected target landmark matrix `reflectionDiag * benchmarkLandmarkA` for the `3 × 3`
TMP benchmark. -/
noncomputable def benchmarkLandmarkB : Matrix (Fin 2) (Fin 3) ℝ :=
  reflectionDiag * benchmarkLandmarkA

private lemma canonicalPlacement_benchmark_zero_one (P : TMPParams) :
    canonicalPlacement P otPlusFlatBenchmark3x3 0 1 = greenVec P true + blueVec P false := by
  rw [canonicalPlacement_eq_sum]
  change (∑ i : Fin 0, _) + (∑ j : Fin 1, _) = _
  simp [otPlusFlatBenchmark3x3]

private lemma det_center_mul_transpose_benchmarkLandmarkA_pos :
    0 < (centerLandmarks benchmarkLandmarkA * (centerLandmarks benchmarkLandmarkA)ᵀ).det := by
  let M := benchmarkLandmarkA
  let C := centerLandmarks M
  have hdet_id : (C * Cᵀ).det =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) ^ 2 + (C 0 0 * C 1 2 - C 0 2 * C 1 0) ^ 2 +
        (C 0 1 * C 1 2 - C 0 2 * C 1 1) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  have hcross : (M 0 1 - M 0 0) * (M 1 2 - M 1 0) - (M 0 2 - M 0 0) * (M 1 1 - M 1 0) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) - (C 0 0 * C 1 2 - C 0 2 * C 1 0) +
        (C 0 1 * C 1 2 - C 0 2 * C 1 1) := by
    simp only [C, centerLandmarks_apply]
    ring
  have hM01 : M 0 1 - M 0 0 = 2 * (standardTMPParams.m - standardTMPParams.l) := by
    simp only [M, benchmarkLandmarkA, tessLandmarkMatrix_apply, benchmarkSamplePts,
      Matrix.cons_val_zero, Matrix.cons_val_one, tessCellCenter2D_def, cellCenter2D_def,
      canonicalPlacement_benchmark_zero_zero, canonicalPlacement_benchmark_two_zero]
    have hc0 : otPlusFlatBenchmark3x3 0 0 = .otPlus := rfl
    have hc2 : otPlusFlatBenchmark3x3 2 0 = .otPlus := rfl
    rw [hc0, hc2]
    simp only [PiLp.add_apply, PiLp.zero_apply, horizVec_zero, blueVec_zero, Bool.false_eq_true,
      ↓reduceIte]
    ring
  have hM11 : M 1 1 - M 1 0 = 0 := by
    simp only [M, benchmarkLandmarkA, tessLandmarkMatrix_apply, benchmarkSamplePts,
      Matrix.cons_val_zero, Matrix.cons_val_one, tessCellCenter2D_def, cellCenter2D_def,
      canonicalPlacement_benchmark_zero_zero, canonicalPlacement_benchmark_two_zero]
    have hc0 : otPlusFlatBenchmark3x3 0 0 = .otPlus := rfl
    have hc2 : otPlusFlatBenchmark3x3 2 0 = .otPlus := rfl
    rw [hc0, hc2]
    simp only [PiLp.add_apply, PiLp.zero_apply, horizVec_one, blueVec_one, Bool.false_eq_true,
      ↓reduceIte]
    ring
  have hM12 : M 1 2 - M 1 0 = standardTMPParams.l * Real.sin standardTMPParams.θ₀ := by
    have hpt0 : benchmarkSamplePts 0 = (0, 0) := rfl
    have hpt2 : benchmarkSamplePts 2 = (0, 1) := rfl
    simp only [M, benchmarkLandmarkA, tessLandmarkMatrix_apply, hpt0, hpt2, tessCellCenter2D_def,
      cellCenter2D_def, canonicalPlacement_benchmark_zero_zero,
      canonicalPlacement_benchmark_zero_one]
    have hc0 : otPlusFlatBenchmark3x3 0 0 = .otPlus := rfl
    have hc1 : otPlusFlatBenchmark3x3 0 1 = .otPlus := rfl
    rw [hc0, hc1]
    simp only [PiLp.add_apply, PiLp.zero_apply, greenVec_one, CellPhase.greenOpen_otPlus,
      ↓reduceIte, blueVec_one, Bool.false_eq_true]
    ring
  have hpos : 0 < (M 0 1 - M 0 0) * (M 1 2 - M 1 0) - (M 0 2 - M 0 0) * (M 1 1 - M 1 0) := by
    rw [hM01, hM11, hM12, mul_zero, sub_zero]
    exact mul_pos (mul_pos two_pos standardTMPParams.m_sub_l_pos)
      (mul_pos standardTMPParams.l_pos standardTMPParams.sin_θ₀_pos)
  rw [hdet_id]
  by_contra hle
  push Not at hle
  have h0 : C 0 0 * C 1 1 - C 0 1 * C 1 0 = 0 := by
    nlinarith [sq_nonneg (C 0 0 * C 1 2 - C 0 2 * C 1 0),
      sq_nonneg (C 0 1 * C 1 2 - C 0 2 * C 1 1)]
  have h1 : C 0 0 * C 1 2 - C 0 2 * C 1 0 = 0 := by
    nlinarith [sq_nonneg (C 0 0 * C 1 1 - C 0 1 * C 1 0),
      sq_nonneg (C 0 1 * C 1 2 - C 0 2 * C 1 1)]
  have h2 : C 0 1 * C 1 2 - C 0 2 * C 1 1 = 0 := by
    nlinarith [sq_nonneg (C 0 0 * C 1 1 - C 0 1 * C 1 0),
      sq_nonneg (C 0 0 * C 1 2 - C 0 2 * C 1 0)]
  linarith

private lemma det_norm_mul_transpose_benchmarkLandmarkA_pos :
    0 < (normalizeLandmarks benchmarkLandmarkA * (normalizeLandmarks benchmarkLandmarkA)ᵀ).det := by
  have hmul : normalizeLandmarks benchmarkLandmarkA * (normalizeLandmarks benchmarkLandmarkA)ᵀ =
      (‖centerLandmarks benchmarkLandmarkA‖⁻¹ * ‖centerLandmarks benchmarkLandmarkA‖⁻¹) •
        (centerLandmarks benchmarkLandmarkA * (centerLandmarks benchmarkLandmarkA)ᵀ) := by
    rw [normalizeLandmarks_def, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, smul_smul]
  rw [hmul, Matrix.det_smul, Fintype.card_fin]
  have hinv_pos : 0 < ‖centerLandmarks benchmarkLandmarkA‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (centerLandmarks_benchmark_ne_zero standardTMPParams))
  exact mul_pos (pow_pos (mul_pos hinv_pos hinv_pos) 2)
    det_center_mul_transpose_benchmarkLandmarkA_pos

/-- On the `3 × 3` TMP benchmark `benchmarkLandmarkA` and its reflection `benchmarkLandmarkB`, the
normalized cross-covariance determinant is strictly negative. -/
theorem det_benchmarkLandmarkA_mul_transpose_lt_zero :
    (normalizeLandmarks benchmarkLandmarkA * (normalizeLandmarks benchmarkLandmarkB)ᵀ).det < 0 := by
  rw [benchmarkLandmarkB, normalizeLandmarks_orthogonal_mul reflectionDiag_orthogonal,
    Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.det_mul, Matrix.det_transpose,
    det_reflectionDiag]
  linarith [det_norm_mul_transpose_benchmarkLandmarkA_pos]

/-- The reflection `reflectionDiag ∈ O(2)` aligns `benchmarkLandmarkA` and `benchmarkLandmarkB`
with zero Procrustes shape distance. -/
theorem procrustesShapeDistance_benchmarkLandmark_eq_zero :
    procrustesShapeDistance benchmarkLandmarkA benchmarkLandmarkB = 0 := by
  have h := procrustesShapeDistance_orthogonal_smul_add_constCols (by norm_num : (0 : ℝ) < 1)
    reflectionDiag_orthogonal benchmarkLandmarkA (fun _ ↦ 0)
  have hzero : (Matrix.of fun (_ : Fin 2) (_ : Fin 3) ↦ (0 : ℝ)) = 0 := by ext i j; rfl
  rw [one_smul, hzero, add_zero, ← benchmarkLandmarkB] at h
  exact h

/-- Every proper rotation `R ∈ SO(2)` incurs strictly positive Procrustes error between the
`3 × 3` TMP landmark configuration `benchmarkLandmarkA` and `benchmarkLandmarkB`. -/
theorem norm_mul_benchmarkLandmark_sub_pos_of_isProperRotation {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : IsProperRotation R) :
    0 < ‖R * normalizeLandmarks benchmarkLandmarkA - normalizeLandmarks benchmarkLandmarkB‖ := by
  refine norm_pos_iff.mpr fun hsub ↦ not_isProperRotation_reflectionDiag ?_
  have hmul : (R - reflectionDiag) * normalizeLandmarks benchmarkLandmarkA = 0 := by
    rw [Matrix.sub_mul, sub_eq_zero]
    rw [sub_eq_zero] at hsub
    rwa [benchmarkLandmarkB, normalizeLandmarks_orthogonal_mul reflectionDiag_orthogonal] at hsub
  have hgram : (R - reflectionDiag) *
      (normalizeLandmarks benchmarkLandmarkA * (normalizeLandmarks benchmarkLandmarkA)ᵀ) = 0 := by
    rw [← Matrix.mul_assoc, hmul, Matrix.zero_mul]
  have hunit : IsUnit (normalizeLandmarks benchmarkLandmarkA *
      (normalizeLandmarks benchmarkLandmarkA)ᵀ).det :=
    det_norm_mul_transpose_benchmarkLandmarkA_pos.ne'.isUnit
  have hdiff : R - reflectionDiag = 0 := by
    have h := congrArg
      (· * (normalizeLandmarks benchmarkLandmarkA * (normalizeLandmarks benchmarkLandmarkA)ᵀ)⁻¹)
      hgram
    rwa [Matrix.zero_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one] at h
  rwa [sub_eq_zero.mp hdiff] at hR

end Papers.arxiv_2107_05139

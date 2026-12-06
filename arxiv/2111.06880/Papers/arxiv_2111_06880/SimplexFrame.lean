module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Muller, Elina Robeva, Konstantin
   Usevich, "Robust Eigenvectors of Symmetric Tensors", arXiv:2111.06880 (v3),
   https://arxiv.org/abs/2111.06880, DOI: https://doi.org/10.1137/21M1462052. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2111_06880.TensorPowerMethod

/-!
# Regular Simplex Frames, Canonical Simplex Construction, and Simplex Tensors

Unit regular $n$-simplex frames, their rank and one-dimensional all-ones kernel, the explicit
canonical construction of regular $n$-simplex frames in $\mathbb{R}^n$, the planar Mercedes-Benz
frame, regular simplex tensors and their frame-column eigenpairs, and the order-$4$ planar circle
fixed-point behavior from Sections 4.3 and 4.4 of Tommi Muller, Elina Robeva, and Konstantin
Usevich, *Robust Eigenvectors of Symmetric Tensors*, `arXiv:2111.06880v3`, formalized under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_06880.IsUnitRegularSimplexFrame`,
  `Papers.arxiv_2111_06880.isUnitRegularSimplexFrame_iff_inner`: unit regular $n$-simplex frames,
  tight-frame/Parseval identities, and inner-product characterization.
* `Papers.arxiv_2111_06880.IsUnitRegularSimplexFrame.rank_eq`,
  `Papers.arxiv_2111_06880.IsUnitRegularSimplexFrame.mulVec_eq_zero_iff_const`: rank $n$ and
  kernel $\ker(\mathbf{V}) = \mathbb{R} \cdot (1, \dots, 1)^\top$.
* `Papers.arxiv_2111_06880.canonicalRegularSimplexMatrix`,
  `Papers.arxiv_2111_06880.isUnitRegularSimplexFrame_canonicalRegularSimplexMatrix`: systematic
  regular $n$-simplex frame construction in $\mathbb{R}^n$ for $n \ge 1$, plus `mercedesBenzMatrix`.
* `Papers.arxiv_2111_06880.regularSimplexTensor`, `Papers.arxiv_2111_06880.signedSimplexSet`,
  `Papers.arxiv_2111_06880.simplexSectorBoundary`, `Papers.arxiv_2111_06880.convergenceRegion`:
  regular simplex tensors, signed vertices, sector boundaries, and frame-column eigenpairs.
* `Papers.arxiv_2111_06880.euclidVecContract_regularSimplexTensor_four`,
  `Papers.arxiv_2111_06880.tensorPowerMap_regularSimplexTensor_four_fixed_of_norm_eq_one`,
  `Papers.arxiv_2111_06880.errata_thm4_6_d4_nonunit_not_fixed`: exact $d = 4$ contraction, unit
  circle fixed points, and non-unit counterexample.

## Source correspondence

* `main_revision1.tex`, Sections 4.3–4.4:
  - Eq. (4.9) (`main_revision1.tex:503–508`) -> `IsUnitRegularSimplexFrame`, `mercedesBenzMatrix`,
    `isUnitRegularSimplexFrame_mercedesBenzMatrix`.
  - Gram action, rank $n$, and $\ker(\mathbf{V}) = \mathrm{span}\{(1, \dots, 1)^\top\}$
    (`main_revision1.tex:546–557`) -> `IsUnitRegularSimplexFrame.transpose_mul_self_apply`,
    `IsUnitRegularSimplexFrame.transpose_mul_self_mulVec_ones`,
    `IsUnitRegularSimplexFrame.rank_eq`, `IsUnitRegularSimplexFrame.mulVec_eq_zero_iff_const`.
  - Eq. (4.10) (`main_revision1.tex:558–560`) -> `regularSimplexTensor`,
    `isEuclidEigenpair_regularSimplexTensor_frameCol_even`,
    `isEuclidEigenpair_regularSimplexTensor_frameCol_odd`.
  - Eq. (4.11) (`main_revision1.tex:565–570`) -> `canonicalRegularSimplexMatrix`,
    `frameCol_canonicalRegularSimplexMatrix_castSucc`,
    `frameCol_canonicalRegularSimplexMatrix_last`,
    `isUnitRegularSimplexFrame_canonicalRegularSimplexMatrix`.
  - Theorem 4.7 ($d = 4$ case, `main_revision1.tex:608–611`) ->
    `euclidVecContract_regularSimplexTensor_four`, `tensorPowerMap_regularSimplexTensor_four`,
    `isEuclidEigenpair_regularSimplexTensor_four_of_norm_eq_one`,
    `tensorPowerMap_regularSimplexTensor_four_fixed_of_norm_eq_one`,
    `iterate_tensorPowerMap_regularSimplexTensor_four`.

## Formalization notes

* `main_revision1.tex:610` (Theorem 4.7, `arXiv:2111.06880v3`): states for $d = 4$ that "any
  initializing vector $\mathbf{x}_0$ is a fixed point of the tensor power method." Literally, the
  normalized tensor power map satisfies $\varphi(0) = 0$ and $\varphi(\mathbf{x}_0) =
  \|\mathbf{x}_0\|^{-1} \mathbf{x}_0$ for $\mathbf{x}_0 \ne 0$, so every nonzero vector is fixed
  after one step and fixed literally iff $\|\mathbf{x}_0\| = 1$ (or $\mathbf{x}_0 = 0$). Witnessed
  on the Mercedes-Benz frame by `Papers.arxiv_2111_06880.errata_thm4_6_d4_nonunit_not_fixed`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2111_06880
open CubicTensor Matrix EuclideanSpace Filter

/-! ### Unit regular `n`-simplex frames, tight-frame identities, rank, and kernel -/
section UnitRegularSimplexFrame
variable {n : ℕ}

private lemma sum_sub_sq_eq {m : ℕ} (c : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, (c i - c j) ^ 2 =
      2 * (m : ℝ) * (∑ i : Fin m, c i ^ 2) - 2 * (∑ i : Fin m, c i) ^ 2 := by
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hconst : ∑ i : Fin m, (m : ℝ) * c i ^ 2 = (m : ℝ) * ∑ i : Fin m, c i ^ 2 := by
    rw [Finset.mul_sum]
  have hcross : ∑ i : Fin m, ∑ j : Fin m, 2 * c i * c j = 2 * (∑ i : Fin m, c i) ^ 2 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hconst, hcross]; ring

/-- A matrix `Φ : Matrix (Fin n) (Fin (n + 1)) ℝ` forms a unit regular `n`-simplex frame if
`1 ≤ n` and `Φ` is a regular simplex ETF with parameters `A = (n + 1) / n`, `b = 1`, and
`a = 1 / n`. -/
@[expose] def IsUnitRegularSimplexFrame (Φ : Matrix (Fin n) (Fin (n + 1)) ℝ) : Prop :=
  1 ≤ n ∧ Φ.IsRegularSimplexETF (((n : ℝ) + 1) / (n : ℝ)) 1 (1 / (n : ℝ))
/-- Definitional unfolding of `IsUnitRegularSimplexFrame`. -/
theorem isUnitRegularSimplexFrame_def (Φ : Matrix (Fin n) (Fin (n + 1)) ℝ) :
    IsUnitRegularSimplexFrame Φ =
      (1 ≤ n ∧ Φ.IsRegularSimplexETF (((n : ℝ) + 1) / (n : ℝ)) 1 (1 / (n : ℝ))) := rfl
/-- Characterization of `IsUnitRegularSimplexFrame` via `Matrix.IsRegularSimplexETF`. -/
@[simp, grind =] theorem isUnitRegularSimplexFrame_iff {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ} :
    IsUnitRegularSimplexFrame Φ ↔
      1 ≤ n ∧ Φ.IsRegularSimplexETF (((n : ℝ) + 1) / (n : ℝ)) 1 (1 / (n : ℝ)) := Iff.rfl
/-- Ambient dimension lower bound `1 ≤ n` of a unit regular `n`-simplex frame. -/
theorem IsUnitRegularSimplexFrame.one_le {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}
    (h : IsUnitRegularSimplexFrame Φ) : 1 ≤ n := h.1
/-- Underlying `Matrix.IsRegularSimplexETF` property of a unit regular `n`-simplex frame. -/
theorem IsUnitRegularSimplexFrame.isRegularSimplexETF {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}
    (h : IsUnitRegularSimplexFrame Φ) :
    Φ.IsRegularSimplexETF (((n : ℝ) + 1) / (n : ℝ)) 1 (1 / (n : ℝ)) := h.2
/-- Every column of a unit regular `n`-simplex frame has unit Euclidean norm. -/
theorem IsUnitRegularSimplexFrame.norm_frameCol_eq_one {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}
    (h : IsUnitRegularSimplexFrame Φ) (j : Fin (n + 1)) : ‖Φ.frameCol j‖ = 1 := by
  have hsq := h.isRegularSimplexETF.isSimplexETF.isETF.isEquiangular.norm_frameCol_sq j
  nlinarith [norm_nonneg (Φ.frameCol j)]
/-- Distinct columns of a unit regular `n`-simplex frame have inner product `-(1 / n)`. -/
theorem IsUnitRegularSimplexFrame.inner_frameCol_of_ne {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}
    (h : IsUnitRegularSimplexFrame Φ) {j k : Fin (n + 1)} (hjk : j ≠ k) :
    ⟪Φ.frameCol j, Φ.frameCol k⟫_ℝ = -(1 / (n : ℝ)) :=
  h.isRegularSimplexETF.inner_frameCol_of_ne hjk
/-- The columns of a unit regular `n`-simplex frame sum to zero. -/
theorem IsUnitRegularSimplexFrame.sum_frameCol_eq_zero {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}
    (h : IsUnitRegularSimplexFrame Φ) : ∑ j : Fin (n + 1), Φ.frameCol j = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, h.one_le⟩⟩
  exact h.isRegularSimplexETF.sum_frameCol_eq_zero
/-- Tight-frame matrix identity `Φ * Φᵀ = ((n + 1) / n) • 1` for a unit regular `n`-simplex
frame. -/
theorem IsUnitRegularSimplexFrame.mul_transpose_eq_smul_one {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}
    (h : IsUnitRegularSimplexFrame Φ) :
    Φ * Φᵀ = (((n : ℝ) + 1) / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simpa using h.isRegularSimplexETF.isSimplexETF.isETF.isTightFrameMatrix.2

/-- Parseval identity `∑ j, ⟪Φ.frameCol j, x⟫_ℝ ^ 2 = ((n + 1) / n) * ‖x‖ ^ 2` for a unit
regular `n`-simplex frame. -/
theorem IsUnitRegularSimplexFrame.sum_inner_sq_eq {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}
    (h : IsUnitRegularSimplexFrame Φ) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (n + 1), ⟪Φ.frameCol j, x⟫_ℝ ^ 2 = (((n : ℝ) + 1) / (n : ℝ)) * ‖x‖ ^ 2 := by
  have htf := (isTightFrame_frameCol_iff_isTightFrameMatrix).mpr
    h.isRegularSimplexETF.isSimplexETF.isETF.isTightFrameMatrix
  have hbd := (InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isTightFrame_iff.mp htf)).2.2 x
  have hsum : ∑ j : Fin (n + 1), ⟪Φ.frameCol j, x⟫_ℝ ^ 2 =
      ∑' j : Fin (n + 1), ‖⟪Φ.frameCol j, x⟫_ℝ‖ ^ 2 := by
    rw [tsum_fintype]; simp [Real.norm_eq_abs, sq_abs]
  rw [hsum]; exact le_antisymm hbd.2.2 hbd.2.1

/-- Tight-frame reconstruction identity for a unit regular `n`-simplex frame:
`x = (n / (n + 1)) • ∑ j, ⟪Φ.frameCol j, x⟫_ℝ • Φ.frameCol j`. -/
theorem IsUnitRegularSimplexFrame.eq_smul_sum_inner_frameCol
    {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ} (h : IsUnitRegularSimplexFrame Φ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x = ((n : ℝ) / ((n : ℝ) + 1)) • ∑ j : Fin (n + 1), ⟪Φ.frameCol j, x⟫_ℝ • Φ.frameCol j := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.one_le
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ext_inner_right ℝ fun y ↦ ?_
  have hsum_inner : ∑ j : Fin (n + 1), ⟪Φ.frameCol j, x⟫_ℝ * ⟪Φ.frameCol j, y⟫_ℝ =
      (((n : ℝ) + 1) / (n : ℝ)) * ⟪x, y⟫_ℝ := by
    have hp := h.sum_inner_sq_eq (x + y); have hx := h.sum_inner_sq_eq x
    have hy := h.sum_inner_sq_eq y; simp_rw [inner_add_right, add_sq] at hp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hx, hy, norm_add_sq_real] at hp
    have h2 : ∑ j : Fin (n + 1), 2 * ⟪Φ.frameCol j, x⟫_ℝ * ⟪Φ.frameCol j, y⟫_ℝ =
        2 * ∑ j : Fin (n + 1), ⟪Φ.frameCol j, x⟫_ℝ * ⟪Φ.frameCol j, y⟫_ℝ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  rw [inner_smul_left, RCLike.conj_to_real, sum_inner]
  simp_rw [inner_smul_left, RCLike.conj_to_real]; rw [hsum_inner]; field_simp

/-- Vectors in `EuclideanSpace ℝ (Fin n)` are uniquely determined by their inner products against
the columns of a unit regular `n`-simplex frame. -/
theorem IsUnitRegularSimplexFrame.ext_inner {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) {x y : EuclideanSpace ℝ (Fin n)}
    (h : ∀ j : Fin (n + 1), ⟪Φ.frameCol j, x⟫_ℝ = ⟪Φ.frameCol j, y⟫_ℝ) : x = y := by
  rw [hΦ.eq_smul_sum_inner_frameCol x, hΦ.eq_smul_sum_inner_frameCol y]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [h j]

/-- Entries of the `(n + 1) × (n + 1)` Gram matrix `Φᵀ * Φ` of a unit regular `n`-simplex frame:
`1` on the diagonal and `-(1 / n)` off the diagonal. -/
theorem IsUnitRegularSimplexFrame.transpose_mul_self_apply {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}
    (h : IsUnitRegularSimplexFrame Φ) (j k : Fin (n + 1)) :
    (Φᵀ * Φ) j k = if j = k then 1 else -(1 / (n : ℝ)) := by
  have heq : (Φᵀ * Φ) j k = ⟪Φ.frameCol j, Φ.frameCol k⟫_ℝ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.inner_frameCol_eq_conjTranspose_mul Φ j k).symm
  rw [heq]; by_cases hjk : j = k
  · subst hjk; simp [h.norm_frameCol_eq_one]
  · simp [hjk, h.inner_frameCol_of_ne hjk]

/-- The Gram matrix `Φᵀ * Φ` of a unit regular `n`-simplex frame annihilates the all-ones vector
`(1, ..., 1)ᵀ ∈ ℝ^(n + 1)`. -/
theorem IsUnitRegularSimplexFrame.transpose_mul_self_mulVec_ones
    {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ} (h : IsUnitRegularSimplexFrame Φ) :
    (Φᵀ * Φ) *ᵥ (fun _ : Fin (n + 1) ↦ (1 : ℝ)) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h.one_le; omega)
  funext j; simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), h.transpose_mul_self_apply j j,
    ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc)]
  have hoff : ∑ k ∈ Finset.univ.erase j, (Φᵀ * Φ) j k = (n : ℝ) * -(1 / (n : ℝ)) := by
    rw [Finset.sum_congr rfl fun k hk ↦ by
        rw [h.transpose_mul_self_apply j k,
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc (Finset.ne_of_mem_erase hk).symm)],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hoff]; field_simp; ring

/-- Every unit regular `n`-simplex frame matrix `Φ : Matrix (Fin n) (Fin (n + 1)) ℝ` has rank
`n`. -/
theorem IsUnitRegularSimplexFrame.rank_eq {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}
    (h : IsUnitRegularSimplexFrame Φ) : Φ.rank = n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.one_le
  have hc_pos : (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ) := by positivity
  have hdet : ((((n : ℝ) + 1) / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
    exact pow_ne_zero n hc_pos.ne'
  rw [← Matrix.rank_self_mul_transpose, h.mul_transpose_eq_smul_one,
    Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]

/-- The kernel of a unit regular `n`-simplex frame matrix `Φ : Matrix (Fin n) (Fin (n + 1)) ℝ`
is the one-dimensional span of `(1, ..., 1)ᵀ`: `Φ *ᵥ c = 0` holds if and only if `c` is a constant
vector. -/
theorem IsUnitRegularSimplexFrame.mulVec_eq_zero_iff_const {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}
    (h : IsUnitRegularSimplexFrame Φ) (c : Fin (n + 1) → ℝ) :
    Φ *ᵥ c = 0 ↔ ∃ t : ℝ, c = fun _ ↦ t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.one_le
  constructor
  · intro hc
    have hdot : c ⬝ᵥ ((Φᵀ * Φ) *ᵥ c) = 0 := by
      rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero, dotProduct_zero]
    have hexp : c ⬝ᵥ ((Φᵀ * Φ) *ᵥ c) =
        (((n : ℝ) + 1) / (n : ℝ)) * (∑ j : Fin (n + 1), c j ^ 2) -
          (1 / (n : ℝ)) * (∑ j : Fin (n + 1), c j) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec]
      have hrow (j : Fin (n + 1)) :
          c j * (∑ k : Fin (n + 1), (Φᵀ * Φ) j k * c k) =
            (((n : ℝ) + 1) / (n : ℝ)) * c j ^ 2 -
              (1 / (n : ℝ)) * c j * ∑ k : Fin (n + 1), c k := by
        have hterm (k : Fin (n + 1)) : (Φᵀ * Φ) j k * c k =
            (if k = j then (1 + 1 / (n : ℝ)) * c j else 0) - (1 / (n : ℝ)) * c k := by
          rw [h.transpose_mul_self_apply j k]; by_cases hkj : k = j
          · subst hkj; simp; ring
          · have hjk : j ≠ k := Ne.symm hkj; simp [hkj, hjk]
        simp_rw [hterm, Finset.sum_sub_distrib]; rw [Finset.sum_ite_eq' Finset.univ j]
        simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]; field_simp
      simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1; simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hlag : ∑ j : Fin (n + 1), ∑ k : Fin (n + 1), (c j - c k) ^ 2 = 0 := by
      have hss := sum_sub_sq_eq c; push_cast at hss
      have hmul : 2 * (n : ℝ) * (c ⬝ᵥ ((Φᵀ * Φ) *ᵥ c)) = 0 := by rw [hdot, mul_zero]
      rw [hexp] at hmul
      have hsimp : 2 * (n : ℝ) * ((((n : ℝ) + 1) / (n : ℝ)) * (∑ j : Fin (n + 1), c j ^ 2) -
          (1 / (n : ℝ)) * (∑ j : Fin (n + 1), c j) ^ 2) =
          2 * ((n : ℝ) + 1) * (∑ j : Fin (n + 1), c j ^ 2) -
            2 * (∑ j : Fin (n + 1), c j) ^ 2 := by field_simp [hn_pos.ne']
      linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _] at hlag
    refine ⟨c 0, funext fun j ↦ ?_⟩
    have hj := hlag j (Finset.mem_univ j)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hj
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hj 0 (Finset.mem_univ 0)))
  · rintro ⟨t, rfl⟩
    funext i; simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, Pi.zero_apply]
    have hcol : ∑ j : Fin (n + 1), Φ i j = 0 := by
      simpa [frameCol_apply, WithLp.ofLp_sum, Finset.sum_apply] using
        congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) h.sum_frameCol_eq_zero
    rw [hcol, zero_mul]

/-- Characterization of unit regular `n`-simplex frames (`1 ≤ n`) solely in terms of unit column
norms and pairwise inner products `-(1 / n)`. -/
theorem isUnitRegularSimplexFrame_iff_inner (hn : 1 ≤ n)
    {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ} :
    IsUnitRegularSimplexFrame Φ ↔
      (∀ j, ‖Φ.frameCol j‖ = 1) ∧
      (∀ j k, j ≠ k → ⟪Φ.frameCol j, Φ.frameCol k⟫_ℝ = -(1 / (n : ℝ))) := by
  classical
  refine ⟨fun h ↦ ⟨h.norm_frameCol_eq_one, fun _ _ hjk ↦ h.inner_frameCol_of_ne hjk⟩, ?_⟩
  rintro ⟨hnorm, hinner⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiag (j : Fin (n + 1)) : ⟪Φ.frameCol j, Φ.frameCol j⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm j, one_pow]
  have hsum_zero : ∑ j : Fin (n + 1), Φ.frameCol j = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_; rw [sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hdiag j]
    have hoff : ∑ k ∈ Finset.univ.erase j, ⟪Φ.frameCol j, Φ.frameCol k⟫_ℝ =
        (n : ℝ) * -(1 / (n : ℝ)) := by
      rw [Finset.sum_congr rfl fun k hk ↦ hinner j k (Finset.ne_of_mem_erase hk).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [hoff]; field_simp; ring
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ Φ.frameCol i.castSucc
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hnorm0 : ‖∑ i : Fin n, c i • v i‖ ^ 2 = 0 := by rw [hc, norm_zero, zero_pow two_ne_zero]
    have hquad : ‖∑ i : Fin n, c i • v i‖ ^ 2 =
        (1 + 1 / (n : ℝ)) * ∑ i : Fin n, c i ^ 2 - (1 / (n : ℝ)) * (∑ i : Fin n, c i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      have hterm (i : Fin n) : ⟪c i • v i, ∑ j : Fin n, c j • v j⟫_ℝ =
          (1 + 1 / (n : ℝ)) * c i ^ 2 - (1 / (n : ℝ)) * c i * ∑ j : Fin n, c j := by
        rw [inner_smul_left, RCLike.conj_to_real, inner_sum]
        have hj (j : Fin n) : ⟪v i, c j • v j⟫_ℝ =
            (if j = i then (1 + 1 / (n : ℝ)) * c i else 0) - (1 / (n : ℝ)) * c j := by
          rw [inner_smul_right]; by_cases hji : j = i
          · subst hji; simp only [v, ↓reduceIte, hdiag]; ring
          · have hne : i.castSucc ≠ j.castSucc := fun e ↦ hji (Fin.castSucc_injective n e).symm
            simp only [v, hji, ↓reduceIte, hinner i.castSucc j.castSucc hne]; ring
        simp_rw [hj, Finset.sum_sub_distrib]; rw [Finset.sum_ite_eq' Finset.univ i]
        simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [show ∑ x : Fin n, 1 / (n : ℝ) * c x * ∑ j : Fin n, c j =
          1 / (n : ℝ) * (∑ x : Fin n, c x) ^ 2 by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]]
    have hcs : (∑ i : Fin n, c i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, c i ^ 2 := by
      have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (c i - c j) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [sum_sub_sq_eq c]
    have hle : (1 / (n : ℝ)) * ∑ i : Fin n, c i ^ 2 ≤ 0 := by
      have hdiv : (1 / (n : ℝ)) * (∑ i : Fin n, c i) ^ 2 ≤ ∑ i : Fin n, c i ^ 2 := by
        simpa [one_div, inv_mul_cancel_left₀ hn_pos.ne'] using
          mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      linarith
    have hsum_c : ∑ i : Fin n, c i ^ 2 = 0 := by
      nlinarith [Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (c i),
        show (0 : ℝ) < 1 / (n : ℝ) by positivity]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsum_c
    exact fun i ↦ sq_eq_zero_iff.mp (hsum_c i (Finset.mem_univ i))
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card hli).trans (by rw [Fintype.card_fin, finrank_euclideanSpace_fin]))
  have htight_mul : Φ * Φᵀ = (((n : ℝ) + 1) / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    apply Matrix.toEuclideanLin.injective
    refine LinearMap.ext_on_range (v := v) (by rw [hspan]) fun k ↦ ?_; ext i
    have hmul_row : (Matrix.toEuclideanLin (Φ * Φᵀ) (v k)) i =
        ∑ j : Fin (n + 1), Φ i j * ⟪Φ.frameCol j, Φ.frameCol k.castSucc⟫_ℝ := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, Finset.sum_mul, PiLp.inner_apply, RCLike.inner_apply,
        RCLike.conj_to_real, frameCol_apply, v]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp_rw [mul_assoc]; rw [← Finset.mul_sum]
        exact congrArg (Φ i j * ·) (Finset.sum_congr rfl fun l _ ↦ mul_comm _ _)
    have hjk_eval (j : Fin (n + 1)) :
        Φ i j * ⟪Φ.frameCol j, Φ.frameCol k.castSucc⟫_ℝ =
          (if j = k.castSucc then (1 + 1 / (n : ℝ)) * Φ i k.castSucc else 0) -
            (1 / (n : ℝ)) * Φ i j := by
      by_cases hjk : j = k.castSucc
      · subst hjk; simp only [↓reduceIte, hdiag]; ring
      · simp only [hjk, ↓reduceIte, hinner j k.castSucc hjk]; ring
    have hsum_col : ∑ j : Fin (n + 1), Φ i j = 0 := by
      simpa [frameCol_apply, WithLp.ofLp_sum, Finset.sum_apply] using
        congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hsum_zero
    rw [hmul_row]
    simp_rw [hjk_eval, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ k.castSucc]
    simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hsum_col, mul_zero, sub_zero,
      Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      v, frameCol_apply]; field_simp
  refine isUnitRegularSimplexFrame_iff.mpr ⟨hn, isRegularSimplexETF_iff.mpr ⟨isSimplexETF_iff.mpr
    ⟨isETF_iff.mpr ⟨⟨by positivity, by simpa using htight_mul⟩,
      ⟨zero_lt_one, by positivity, fun j ↦ by rw [hnorm j, one_pow], fun j k hjk ↦ ?_⟩⟩,
      by simp⟩, hinner⟩⟩
  rw [hinner j k hjk, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]

end UnitRegularSimplexFrame

/-! ### Systematic canonical regular `n`-simplex frame and Mercedes-Benz frame -/

section CanonicalAndMercedesBenz

/-- Systematic regular `n`-simplex frame matrix in `ℝ^n` whose first `n` columns are
`√(1 + 1 / n) • e_j - (1 / (n * √n)) * (√(n + 1) - 1) • 1_n` and whose last column is
`-(1 / √n) • 1_n`. -/
@[expose]
noncomputable def canonicalRegularSimplexMatrix (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun (i : Fin n) (j : Fin (n + 1)) ↦
    if (j : ℕ) < n then
      (if (i : ℕ) = (j : ℕ) then √(1 + 1 / (n : ℝ)) else 0) -
        (1 / ((n : ℝ) * √(n : ℝ))) * (√((n : ℝ) + 1) - 1)
    else
      -(1 / √(n : ℝ))
/-- Definitional unfolding of `canonicalRegularSimplexMatrix`. -/
theorem canonicalRegularSimplexMatrix_def (n : ℕ) :
    canonicalRegularSimplexMatrix n = Matrix.of fun (i : Fin n) (j : Fin (n + 1)) ↦
      if (j : ℕ) < n then
        (if (i : ℕ) = (j : ℕ) then √(1 + 1 / (n : ℝ)) else 0) -
          (1 / ((n : ℝ) * √(n : ℝ))) * (√((n : ℝ) + 1) - 1)
      else
        -(1 / √(n : ℝ)) := rfl
/-- Entrywise evaluation of `canonicalRegularSimplexMatrix n` at `(i, j)`. -/
@[simp, grind =] theorem canonicalRegularSimplexMatrix_apply (n : ℕ) (i : Fin n)
    (j : Fin (n + 1)) :
    canonicalRegularSimplexMatrix n i j =
      if (j : ℕ) < n then
        (if (i : ℕ) = (j : ℕ) then √(1 + 1 / (n : ℝ)) else 0) -
          (1 / ((n : ℝ) * √(n : ℝ))) * (√((n : ℝ) + 1) - 1)
      else
        -(1 / √(n : ℝ)) := rfl

/-- Vector formula for the `j`-th column (`j : Fin n`) of `canonicalRegularSimplexMatrix n` in
terms of the standard basis vector `EuclideanSpace.single j 1` and the all-ones vector. -/
theorem frameCol_canonicalRegularSimplexMatrix_castSucc (n : ℕ) (j : Fin n) :
    (canonicalRegularSimplexMatrix n).frameCol j.castSucc =
      √(1 + 1 / (n : ℝ)) • EuclideanSpace.single j (1 : ℝ) -
        ((1 / ((n : ℝ) * √(n : ℝ))) * (√((n : ℝ) + 1) - 1)) •
          WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by
  ext i; by_cases hij : i = j
  · subst hij; simp [canonicalRegularSimplexMatrix_apply, i.isLt]
  · have hij' : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    simp [canonicalRegularSimplexMatrix_apply, j.isLt, hij, hij']

/-- Vector formula for the final column `Fin.last n` of `canonicalRegularSimplexMatrix n`. -/
theorem frameCol_canonicalRegularSimplexMatrix_last (n : ℕ) :
    (canonicalRegularSimplexMatrix n).frameCol (Fin.last n) =
      (-(1 / √(n : ℝ))) • WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by
  ext i; simp [canonicalRegularSimplexMatrix_apply]

/-- For every `n ≥ 1`, `canonicalRegularSimplexMatrix n` is a unit regular `n`-simplex frame. -/
theorem isUnitRegularSimplexFrame_canonicalRegularSimplexMatrix {n : ℕ} (hn : 1 ≤ n) :
    IsUnitRegularSimplexFrame (canonicalRegularSimplexMatrix n) := by
  rw [isUnitRegularSimplexFrame_iff_inner hn]
  set N : ℝ := (n : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  set s : ℝ := √N; set t : ℝ := √(N + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hN
  have hs_sq : s ^ 2 = N := Real.sq_sqrt hN.le
  have ht_sq : t ^ 2 = N + 1 := Real.sq_sqrt (by positivity)
  set a : ℝ := √(1 + 1 / N); set b : ℝ := (1 / (N * s)) * (t - 1)
  have ha_eq : a = t / s := by
    dsimp [a, t, s]; rw [show 1 + 1 / N = (N + 1) / N by field_simp, Real.sqrt_div (by positivity)]
  have ha_sq : a ^ 2 = (N + 1) / N := by rw [ha_eq, div_pow, ht_sq, hs_sq]
  have hNb : N * b = a - 1 / s := by rw [ha_eq]; dsimp [b]; field_simp [hN.ne', hs_pos.ne']
  have hquad_off : -2 * a * b + N * b ^ 2 = -(1 / N) := by
    calc -2 * a * b + N * b ^ 2 = b * (N * b - 2 * a) := by ring
      _ = b * ((a - 1 / s) - 2 * a) := by rw [hNb]
      _ = -b * (a + 1 / s) := by ring
      _ = -((t ^ 2 - 1) / (N * s ^ 2)) := by
          rw [ha_eq]; dsimp [b]; field_simp [hN.ne', hs_pos.ne']; ring
      _ = -(1 / N) := by rw [ht_sq, hs_sq]; field_simp [hN.ne']; ring
  have hcol_cast (p : Fin n) (i : Fin n) :
      canonicalRegularSimplexMatrix n i p.castSucc = (if i = p then a else 0) - b := by
    simp [canonicalRegularSimplexMatrix_apply, p.isLt, Fin.ext_iff, a, b, s, t, N]
  have hcol_last (i : Fin n) :
      canonicalRegularSimplexMatrix n i (Fin.last n) = -(1 / s) := by
    simp [canonicalRegularSimplexMatrix_apply, s, N]
  refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · have hsq : ‖(canonicalRegularSimplexMatrix n).frameCol j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp only [frameCol_apply]
      refine Fin.lastCases (motive := fun j ↦
          ∑ i : Fin n, canonicalRegularSimplexMatrix n i j ^ 2 = 1) ?_ ?_ j
      · simp_rw [hcol_last, neg_sq]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, one_pow,
          hs_sq]
        exact mul_one_div_cancel hN.ne'
      · intro p; simp_rw [hcol_cast p]
        have hterm (i : Fin n) : ((if i = p then a else 0) - b) ^ 2 =
            (if i = p then a ^ 2 - 2 * a * b else 0) + b ^ 2 := by
          by_cases hip : i = p
          · subst hip; simp; ring
          · simp [hip]
        simp_rw [hterm, Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq' Finset.univ p, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        simp only [Finset.mem_univ, ↓reduceIte]
        calc a ^ 2 - 2 * a * b + N * b ^ 2 = a ^ 2 + (-2 * a * b + N * b ^ 2) := by ring
          _ = (N + 1) / N + -(1 / N) := by rw [ha_sq, hquad_off]
          _ = 1 := by field_simp [hN.ne']; ring
    nlinarith [norm_nonneg ((canonicalRegularSimplexMatrix n).frameCol j)]
  · have hcross_last (p : Fin n) :
        ⟪(canonicalRegularSimplexMatrix n).frameCol p.castSucc,
          (canonicalRegularSimplexMatrix n).frameCol (Fin.last n)⟫_ℝ = -(1 / N) := by
      rw [PiLp.inner_apply]; simp only [frameCol_apply, RCLike.inner_apply, RCLike.conj_to_real]
      have hterm (i : Fin n) : canonicalRegularSimplexMatrix n i (Fin.last n) *
          canonicalRegularSimplexMatrix n i p.castSucc =
          -(1 / s) * (if i = p then a else 0) + b / s := by
        rw [hcol_last i, hcol_cast p i]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_ite_eq' Finset.univ p, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [Finset.mem_univ, ↓reduceIte]
      calc -(1 / s) * a + N * (b / s) = (N * b - a) / s := by ring
        _ = (-1 / s) / s := by rw [hNb]; ring
        _ = -(1 / s ^ 2) := by field_simp [hs_pos.ne']
        _ = -(1 / N) := by rw [hs_sq]
    refine Fin.lastCases (motive := fun j ↦ ∀ k, j ≠ k →
        ⟪(canonicalRegularSimplexMatrix n).frameCol j,
          (canonicalRegularSimplexMatrix n).frameCol k⟫_ℝ = -(1 / N)) ?_ ?_ j k hjk
    · intro k'
      refine Fin.lastCases (motive := fun k ↦ Fin.last n ≠ k →
          ⟪(canonicalRegularSimplexMatrix n).frameCol (Fin.last n),
            (canonicalRegularSimplexMatrix n).frameCol k⟫_ℝ = -(1 / N))
        (fun hc ↦ absurd rfl hc) (fun q _ ↦ by rw [real_inner_comm, hcross_last q]) k'
    · intro p k'
      refine Fin.lastCases (motive := fun k ↦ p.castSucc ≠ k →
          ⟪(canonicalRegularSimplexMatrix n).frameCol p.castSucc,
            (canonicalRegularSimplexMatrix n).frameCol k⟫_ℝ = -(1 / N))
        (fun _ ↦ hcross_last p) ?_ k'
      intro q hpq
      have hpq' : p ≠ q := fun e ↦ hpq (congrArg Fin.castSucc e)
      rw [PiLp.inner_apply]; simp only [frameCol_apply, RCLike.inner_apply, RCLike.conj_to_real]
      have hterm (i : Fin n) : canonicalRegularSimplexMatrix n i q.castSucc *
          canonicalRegularSimplexMatrix n i p.castSucc =
          -(if i = p then a * b else 0) - (if i = q then a * b else 0) + b ^ 2 := by
        rw [hcol_cast q i, hcol_cast p i]
        by_cases hip : i = p
        · subst hip; simp [hpq']; ring
        · by_cases hiq : i = q
          · subst hiq; simp [hpq'.symm]; ring
          · simp [hip, hiq]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      rw [Finset.sum_ite_eq' Finset.univ p, Finset.sum_ite_eq' Finset.univ q, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [Finset.mem_univ, ↓reduceIte]; linarith [hquad_off]

/-- The Mercedes-Benz frame matrix in `ℝ^2` with columns `(0, 1)`, `(√3/2, -1/2)`, and
`(-√3/2, -1/2)`. -/
@[expose] noncomputable def mercedesBenzMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![0, Real.sqrt 3 / 2, -Real.sqrt 3 / 2], ![1, -1 / 2, -1 / 2]]
/-- Definitional unfolding of `mercedesBenzMatrix`. -/
theorem mercedesBenzMatrix_def :
    mercedesBenzMatrix =
      Matrix.of ![![0, Real.sqrt 3 / 2, -Real.sqrt 3 / 2], ![1, -1 / 2, -1 / 2]] := rfl
/-- Entrywise evaluation of `mercedesBenzMatrix`. -/
@[simp, grind =] theorem mercedesBenzMatrix_apply (i : Fin 2) (j : Fin 3) :
    mercedesBenzMatrix i j =
      ![![0, Real.sqrt 3 / 2, -Real.sqrt 3 / 2], ![1, -1 / 2, -1 / 2]] i j := rfl

/-- The Mercedes-Benz matrix forms a unit regular `2`-simplex frame. -/
theorem isUnitRegularSimplexFrame_mercedesBenzMatrix :
    IsUnitRegularSimplexFrame mercedesBenzMatrix := by
  rw [isUnitRegularSimplexFrame_iff_inner (by decide)]
  refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · have hsq : ‖mercedesBenzMatrix.frameCol j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      fin_cases j <;> simp <;> ring_nf <;> norm_num
    nlinarith [norm_nonneg (mercedesBenzMatrix.frameCol j)]
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases j <;> fin_cases k <;> simp at hjk ⊢ <;> ring_nf <;> norm_num

end CanonicalAndMercedesBenz

/-! ### Regular simplex tensors, signed vertices, convergence regions, and frame eigenpairs -/

section RegularSimplexTensor
variable {d n : ℕ}

/-- The regular `n`-simplex tensor `∑ j : Fin (n + 1), (Φ.frameCol j)^{\otimes d}` generated
by `Φ : Matrix (Fin n) (Fin (n + 1)) ℝ`. -/
@[expose] noncomputable def regularSimplexTensor (d : ℕ) {n : ℕ}
    (Φ : Matrix (Fin n) (Fin (n + 1)) ℝ) : CubicTensor d n ℝ :=
  symmDecompTensor d (fun _ : Fin (n + 1) ↦ (1 : ℝ)) Φ.frameCol
/-- Definitional unfolding of `regularSimplexTensor`. -/
theorem regularSimplexTensor_def (d : ℕ) (Φ : Matrix (Fin n) (Fin (n + 1)) ℝ) :
    regularSimplexTensor d Φ =
      symmDecompTensor d (fun _ : Fin (n + 1) ↦ (1 : ℝ)) Φ.frameCol := rfl
/-- Every regular simplex tensor is symmetric. -/
theorem isSymmetric_regularSimplexTensor (d : ℕ) (Φ : Matrix (Fin n) (Fin (n + 1)) ℝ) :
    (regularSimplexTensor d Φ).IsSymmetric :=
  isSymmetric_symmDecompTensor d _ _
/-- A unit regular `n`-simplex frame gives a unit-norm symmetric decomposition of
`regularSimplexTensor d Φ`. -/
theorem isSymmetricDecomp_regularSimplexTensor (d : ℕ)
    {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ} (hΦ : IsUnitRegularSimplexFrame Φ) :
    IsSymmetricDecomp (regularSimplexTensor d Φ) (fun _ : Fin (n + 1) ↦ (1 : ℝ)) Φ.frameCol :=
  ⟨hΦ.norm_frameCol_eq_one, regularSimplexTensor_def d Φ⟩
/-- Euclidean contraction formula for `regularSimplexTensor d Φ` when `1 ≤ d`, expanding into
`∑ j, ⟪Φ.frameCol j, x⟫_ℝ ^ (d - 1) • Φ.frameCol j`. -/
theorem euclidVecContract_regularSimplexTensor (hd : 1 ≤ d)
    (Φ : Matrix (Fin n) (Fin (n + 1)) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidVecContract (regularSimplexTensor d Φ) x =
      ∑ j : Fin (n + 1), (⟪Φ.frameCol j, x⟫_ℝ ^ (d - 1)) • Φ.frameCol j := by
  rw [regularSimplexTensor_def, euclidVecContract_symmDecompTensor hd]; simp only [one_mul]

/-- The signed vertex set `{Φ.frameCol j | j} ∪ {-Φ.frameCol j | j}` of `Φ`. -/
@[expose] noncomputable def signedSimplexSet {n : ℕ} (Φ : Matrix (Fin n) (Fin (n + 1)) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range Φ.frameCol ∪ Set.range (-Φ.frameCol)
/-- Definitional unfolding of `signedSimplexSet`. -/
theorem signedSimplexSet_def (Φ : Matrix (Fin n) (Fin (n + 1)) ℝ) :
    signedSimplexSet Φ = Set.range Φ.frameCol ∪ Set.range (-Φ.frameCol) := rfl
/-- Membership characterization for `signedSimplexSet Φ`. -/
@[simp, grind =] theorem mem_signedSimplexSet_iff {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}
    {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ signedSimplexSet Φ ↔ ∃ j : Fin (n + 1), w = Φ.frameCol j ∨ w = -Φ.frameCol j := by
  simp only [signedSimplexSet_def, Set.mem_union, Set.mem_range, Pi.neg_apply]
  exact ⟨fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨j, Or.inl hj.symm⟩) (fun ⟨j, hj⟩ ↦ ⟨j, Or.inr hj.symm⟩),
    fun ⟨j, hj⟩ ↦ hj.elim (fun h ↦ Or.inl ⟨j, h.symm⟩) (fun h ↦ Or.inr ⟨j, h.symm⟩)⟩
/-- Sign-and-index characterization of `signedSimplexSet Φ`. -/
theorem mem_signedSimplexSet_iff_exists_sign {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}
    {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ signedSimplexSet Φ ↔
      ∃ (j : Fin (n + 1)) (s : ℝ), (s = 1 ∨ s = -1) ∧ w = s • Φ.frameCol j := by
  rw [mem_signedSimplexSet_iff]
  exact ⟨fun ⟨j, hj⟩ ↦ hj.elim (fun h ↦ ⟨j, 1, Or.inl rfl, by simpa using h⟩)
      (fun h ↦ ⟨j, -1, Or.inr rfl, by simpa using h⟩),
    fun ⟨j, s, hs, hw⟩ ↦ ⟨j, hs.elim (fun h ↦ Or.inl (by simpa [h] using hw))
      (fun h ↦ Or.inr (by simpa [h] using hw))⟩⟩
/-- Every vector in `signedSimplexSet Φ` has unit Euclidean norm when
`IsUnitRegularSimplexFrame Φ`. -/
theorem norm_eq_one_of_mem_signedSimplexSet {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ signedSimplexSet Φ) : ‖w‖ = 1 := by
  rcases mem_signedSimplexSet_iff.mp hw with ⟨j, rfl | rfl⟩
  · exact hΦ.norm_frameCol_eq_one j
  · rw [norm_neg, hΦ.norm_frameCol_eq_one j]

/-- The sector-boundary set on the unit circle `S¹ ⊆ ℝ^2` for a `2`-simplex frame `Φ`: unit
vectors orthogonal to at least one frame vector `Φ.frameCol j`. -/
@[expose] noncomputable def simplexSectorBoundary (Φ : Matrix (Fin 2) (Fin 3) ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ = 1 ∧ ∃ j : Fin 3, ⟪Φ.frameCol j, u⟫_ℝ = 0}
/-- Definitional unfolding of `simplexSectorBoundary`. -/
theorem simplexSectorBoundary_def (Φ : Matrix (Fin 2) (Fin 3) ℝ) :
    simplexSectorBoundary Φ =
      {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ = 1 ∧ ∃ j : Fin 3, ⟪Φ.frameCol j, u⟫_ℝ = 0} := rfl
/-- Membership characterization for `simplexSectorBoundary Φ`. -/
@[simp, grind =] theorem mem_simplexSectorBoundary_iff {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ simplexSectorBoundary Φ ↔ ‖u‖ = 1 ∧ ∃ j : Fin 3, ⟪Φ.frameCol j, u⟫_ℝ = 0 := Iff.rfl

/-- Basin of convergence of a point `w` under iteration of `tensorPowerMap T`. -/
@[expose] def convergenceRegion (T : CubicTensor d n ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x₀ : EuclideanSpace ℝ (Fin n) |
    Tendsto (fun k : ℕ ↦ (tensorPowerMap T)^[k] x₀) atTop (nhds w)}
/-- Definitional unfolding of `convergenceRegion`. -/
theorem convergenceRegion_def (T : CubicTensor d n ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    convergenceRegion T w =
      {x₀ : EuclideanSpace ℝ (Fin n) |
        Tendsto (fun k : ℕ ↦ (tensorPowerMap T)^[k] x₀) atTop (nhds w)} := rfl
/-- Membership characterization for `convergenceRegion T w`. -/
@[simp, grind =] theorem mem_convergenceRegion_iff {T : CubicTensor d n ℝ}
    {w x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ convergenceRegion T w ↔
      Tendsto (fun k : ℕ ↦ (tensorPowerMap T)^[k] x₀) atTop (nhds w) := Iff.rfl

private lemma euclidVecContract_regularSimplexTensor_frameCol (hd : 1 ≤ d)
    {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ} (hΦ : IsUnitRegularSimplexFrame Φ) (j : Fin (n + 1)) :
    euclidVecContract (regularSimplexTensor d Φ) (Φ.frameCol j) =
      (1 - (-(1 / (n : ℝ))) ^ (d - 1)) • Φ.frameCol j := by
  rw [euclidVecContract_regularSimplexTensor hd,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), real_inner_self_eq_norm_sq,
    hΦ.norm_frameCol_eq_one j, one_pow, one_pow, one_smul]
  have hsum_compl : ∑ k ∈ Finset.univ.erase j, Φ.frameCol k = -Φ.frameCol j :=
    add_eq_zero_iff_eq_neg.mp (by
      have htot := hΦ.sum_frameCol_eq_zero
      rwa [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), add_comm] at htot)
  have hoff : ∑ k ∈ Finset.univ.erase j,
      ⟪Φ.frameCol k, Φ.frameCol j⟫_ℝ ^ (d - 1) • Φ.frameCol k =
      (-((-(1 / (n : ℝ))) ^ (d - 1))) • Φ.frameCol j := by
    rw [Finset.sum_congr rfl fun k hk ↦ by
        rw [hΦ.inner_frameCol_of_ne (Finset.ne_of_mem_erase hk)],
      ← Finset.smul_sum, hsum_compl, smul_neg, ← neg_smul]
  rw [hoff]; nth_rw 1 [← one_smul ℝ (Φ.frameCol j)]; rw [← add_smul, sub_eq_add_neg]

/-- Every column `Φ.frameCol j` of a unit regular `n`-simplex frame (`2 ≤ d`, `d` even) is a
Euclidean eigenpair of `regularSimplexTensor d Φ` with eigenvalue `1 + (1 / n) ^ (d - 1)`. -/
theorem isEuclidEigenpair_regularSimplexTensor_frameCol_even
    {d n : ℕ} (heven : Even d) (hd : 2 ≤ d) {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) (j : Fin (n + 1)) :
    IsEuclidEigenpair (regularSimplexTensor d Φ)
      (1 + (1 / (n : ℝ)) ^ (d - 1)) (Φ.frameCol j) := by
  have hodd : Odd (d - 1) := by obtain ⟨k, rfl⟩ := heven; exact ⟨k - 1, by omega⟩
  refine ⟨norm_ne_zero_iff.mp (by rw [hΦ.norm_frameCol_eq_one j]; norm_num), ?_⟩
  rw [euclidVecContract_regularSimplexTensor_frameCol (by omega) hΦ j, hodd.neg_pow, sub_neg_eq_add]

/-- Every column `Φ.frameCol j` of a unit regular `n`-simplex frame (`d` odd) is a Euclidean
eigenpair of `regularSimplexTensor d Φ` with eigenvalue `1 - (1 / n) ^ (d - 1)`. -/
theorem isEuclidEigenpair_regularSimplexTensor_frameCol_odd
    {d n : ℕ} (hodd : Odd d) {Φ : Matrix (Fin n) (Fin (n + 1)) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) (j : Fin (n + 1)) :
    IsEuclidEigenpair (regularSimplexTensor d Φ)
      (1 - (1 / (n : ℝ)) ^ (d - 1)) (Φ.frameCol j) := by
  have hd : 1 ≤ d := by obtain ⟨k, rfl⟩ := hodd; omega
  have heven : Even (d - 1) := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k, by omega⟩
  refine ⟨norm_ne_zero_iff.mp (by rw [hΦ.norm_frameCol_eq_one j]; norm_num), ?_⟩
  rw [euclidVecContract_regularSimplexTensor_frameCol hd hΦ j, heven.neg_pow]

end RegularSimplexTensor

/-! ### Order-`4` planar regular `2`-simplex fixed points and non-unit counterexample -/

section OrderFourCase

private lemma two_simplex_sum_inner_eq_zero {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪Φ.frameCol 0, x⟫_ℝ + ⟪Φ.frameCol 1, x⟫_ℝ + ⟪Φ.frameCol 2, x⟫_ℝ = 0 := by
  have hsum : ∑ j : Fin 3, ⟪Φ.frameCol j, x⟫_ℝ = 0 := by
    rw [← sum_inner, hΦ.sum_frameCol_eq_zero, inner_zero_left]
  simpa [Fin.sum_univ_three, add_assoc] using hsum

private lemma two_simplex_sum_inner_sq {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪Φ.frameCol 0, x⟫_ℝ ^ 2 + ⟪Φ.frameCol 1, x⟫_ℝ ^ 2 + ⟪Φ.frameCol 2, x⟫_ℝ ^ 2 =
      (3 / 2 : ℝ) * ‖x‖ ^ 2 := by
  have hsq := hΦ.sum_inner_sq_eq x; norm_num at hsq
  simpa [Fin.sum_univ_three, add_assoc] using hsq

/-- Exact contraction formula for any regular `2`-simplex tensor of order `d = 4`:
`euclidVecContract (regularSimplexTensor 4 Φ) x = ((9 / 8) * ‖x‖ ^ 2) • x`. -/
theorem euclidVecContract_regularSimplexTensor_four
    {Φ : Matrix (Fin 2) (Fin 3) ℝ} (hΦ : IsUnitRegularSimplexFrame Φ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    euclidVecContract (regularSimplexTensor 4 Φ) x = ((9 / 8 : ℝ) * ‖x‖ ^ 2) • x := by
  refine hΦ.ext_inner fun j ↦ ?_
  rw [euclidVecContract_regularSimplexTensor (by decide), inner_sum]; simp_rw [inner_smul_right]
  have hinner_val (a b : Fin 3) :
      ⟪Φ.frameCol a, Φ.frameCol b⟫_ℝ = if a = b then (1 : ℝ) else -(1 / 2 : ℝ) := by
    by_cases hab : a = b
    · subst hab; simp [hΦ.norm_frameCol_eq_one]
    · simpa [hab] using hΦ.inner_frameCol_of_ne hab
  have hsum0 := two_simplex_sum_inner_eq_zero hΦ x
  have hsq := two_simplex_sum_inner_sq hΦ x
  have hc : ⟪Φ.frameCol 2, x⟫_ℝ = -(⟪Φ.frameCol 0, x⟫_ℝ + ⟪Φ.frameCol 1, x⟫_ℝ) := by linarith
  have hxsq : ‖x‖ ^ 2 = (2 / 3 : ℝ) * (⟪Φ.frameCol 0, x⟫_ℝ ^ 2 +
      ⟪Φ.frameCol 1, x⟫_ℝ ^ 2 + ⟪Φ.frameCol 2, x⟫_ℝ ^ 2) := by linarith
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp [hinner_val, hΦ.norm_frameCol_eq_one, hc, hxsq] <;> ring
/-- For any regular `2`-simplex frame `Φ`, every nonzero vector `x ∈ ℝ^2` is mapped by
`tensorPowerMap (regularSimplexTensor 4 Φ)` to its unit radial normalization `‖x‖⁻¹ • x`. -/
theorem tensorPowerMap_regularSimplexTensor_four {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    tensorPowerMap (regularSimplexTensor 4 Φ) x = ‖x‖⁻¹ • x := by
  have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcoeff : 0 < (9 / 8 : ℝ) * ‖x‖ ^ 2 := by positivity
  rw [tensorPowerMap_def, euclidVecContract_regularSimplexTensor_four hΦ x, norm_smul,
    Real.norm_eq_abs, abs_of_pos hcoeff, smul_smul, mul_inv]; congr 1; field_simp
/-- Every unit vector `x₀ ∈ S¹ ⊆ ℝ^2` is an eigenpair of `regularSimplexTensor 4 Φ` with
eigenvalue `9 / 8`. -/
theorem isEuclidEigenpair_regularSimplexTensor_four_of_norm_eq_one {Φ : Matrix (Fin 2) (Fin 3) ℝ}
    (hΦ : IsUnitRegularSimplexFrame Φ) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ‖x₀‖ = 1) :
    IsEuclidEigenpair (regularSimplexTensor 4 Φ) (9 / 8 : ℝ) x₀ :=
  ⟨norm_ne_zero_iff.mp (by rw [hx₀]; exact one_ne_zero), by
    rw [euclidVecContract_regularSimplexTensor_four hΦ x₀, hx₀, one_pow, mul_one]⟩
/-- Every unit vector `x₀ ∈ S¹ ⊆ ℝ^2` is a fixed point of
`tensorPowerMap (regularSimplexTensor 4 Φ)`. -/
theorem tensorPowerMap_regularSimplexTensor_four_fixed_of_norm_eq_one
    {Φ : Matrix (Fin 2) (Fin 3) ℝ} (hΦ : IsUnitRegularSimplexFrame Φ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ‖x₀‖ = 1) :
    tensorPowerMap (regularSimplexTensor 4 Φ) x₀ = x₀ := by
  rw [tensorPowerMap_regularSimplexTensor_four hΦ
    (norm_ne_zero_iff.mp (by rw [hx₀]; exact one_ne_zero)), hx₀, inv_one, one_smul]
/-- For every nonzero initializing vector `x₀ ∈ ℝ^2` and `1 ≤ k`, the `k`-th tensor power
iterate of `regularSimplexTensor 4 Φ` equals `‖x₀‖⁻¹ • x₀`. -/
theorem iterate_tensorPowerMap_regularSimplexTensor_four
    {Φ : Matrix (Fin 2) (Fin 3) ℝ} (hΦ : IsUnitRegularSimplexFrame Φ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    (tensorPowerMap (regularSimplexTensor 4 Φ))^[k] x₀ = ‖x₀‖⁻¹ • x₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simpa using tensorPowerMap_regularSimplexTensor_four hΦ hx₀
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact tensorPowerMap_regularSimplexTensor_four_fixed_of_norm_eq_one hΦ
      (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)])
/-- Non-unit fixed-point counterexample for `d = 4`: on the Mercedes-Benz tensor of order `4`,
the non-unit vector `x₀ = 2 • mercedesBenzMatrix.frameCol 0` satisfies
`tensorPowerMap (regularSimplexTensor 4 Φ) x₀ = Φ.frameCol 0 ≠ x₀` (and `tensorPowerMap _ 0 = 0`),
showing that literal fixedness requires `‖x₀‖ = 1` (or `x₀ = 0`). -/
theorem errata_thm4_6_d4_nonunit_not_fixed :
    let Φ := mercedesBenzMatrix
    let x₀ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • Φ.frameCol 0
    x₀ ≠ 0 ∧ tensorPowerMap (regularSimplexTensor 4 Φ) x₀ = Φ.frameCol 0 ∧
      tensorPowerMap (regularSimplexTensor 4 Φ) x₀ ≠ x₀ ∧
      tensorPowerMap (regularSimplexTensor 4 Φ) 0 = 0 := by
  intro Φ x₀; have hΦ := isUnitRegularSimplexFrame_mercedesBenzMatrix
  have hv0 : ‖Φ.frameCol 0‖ = 1 := hΦ.norm_frameCol_eq_one 0
  have hx₀_ne : x₀ ≠ 0 :=
    smul_ne_zero two_ne_zero (norm_ne_zero_iff.mp (by rw [hv0]; exact one_ne_zero))
  have hnorm : ‖x₀‖ = 2 := by
    rw [show x₀ = (2 : ℝ) • Φ.frameCol 0 from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos two_pos, hv0, mul_one]
  have hmap : tensorPowerMap (regularSimplexTensor 4 Φ) x₀ = Φ.frameCol 0 := by
    rw [tensorPowerMap_regularSimplexTensor_four hΦ hx₀_ne, hnorm,
      show x₀ = (2 : ℝ) • Φ.frameCol 0 from rfl, smul_smul]; norm_num
  have hne : tensorPowerMap (regularSimplexTensor 4 Φ) x₀ ≠ x₀ := by
    rw [hmap]; intro heq
    have hn : ‖Φ.frameCol 0‖ = ‖x₀‖ := congrArg norm heq
    rw [hv0, hnorm] at hn; norm_num at hn
  exact ⟨hx₀_ne, hmap, hne,
    (tensorPowerMap_eq_zero_iff _ _).mpr (euclidVecContract_zero (by decide) _)⟩
end OrderFourCase
end Papers.arxiv_2111_06880

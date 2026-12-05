module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Matthew Copeland, Siu Wun Cheung,
   Kevin Huynh, Youngsoo Choi, "Reduced order models for Lagrangian hydrodynamics",
   arXiv:2104.11404, https://arxiv.org/abs/2104.11404, DOI:
   https://doi.org/10.1016/j.cma.2021.114259. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.ModelReduction.Deim
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2104_11404.WeightedNormsAndProjection

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Proper Orthogonal Decomposition and Discrete Empirical Interpolation Bounds

Formalization of the Proper Orthogonal Decomposition (POD) construction, Frobenius projection
optimality, right-orthogonal subspace invariance, singular-value energy truncation criterion, and
Discrete Empirical Interpolation Method (DEIM) error and conditioning bounds from Section 3.5
(`\label{sec:POD}`, lines 903–981) and Section 3.7 (`\label{sec:DEIM}`, lines 1003–1053) of
Dylan Matthew Copeland, Siu Wun Cheung, Kevin Huynh, and Youngsoo Choi, *Reduced order models for
Lagrangian hydrodynamics* (`arXiv:2104.11404`, compiled source `pap_rev.tex`).

## Main declarations

- **Snapshot matrix and Frobenius norm**: `centeredSnapshotMatrix`, `frobeniusNormSq`,
  `frobeniusNormSq_eq_trace`, `frobeniusNormSq_eq_frobenius_norm_sq`,
  `frobeniusNormSq_proj_residual_eq`.
- **POD basis, optimality, and invariance (`\eqref{eq:SVD}`)**: `podBasis`,
  `podBasis_isQOrthonormal`, `pod_projError_eq_tail_sum_sq`, `podBasis_projError_eq_tail_sum_sq`,
  `pod_frobenius_optimal`, `mul_transpose_mul_orthogonal`, `isQOrthonormal_mul_orthogonal`,
  `frobeniusNormSq_proj_mul_orthogonal`.
- **POD energy criterion (`\eqref{eq:energy_criteria}`)**: `podEnergyRatio`,
  `podEnergyRatio_eq_of_isOrderedThinSVD`, `podEnergyRatio_mono`, `podEnergyRatio_le_one`,
  `podEnergyRatio_eq_one_of_ge`, `exists_min_podRank`.
- **DEIM bounds (`\eqref{eq:errorbound_DEIM}`, `\eqref{eq:crudeBound}`,
  `\eqref{eq:tighterBound}`)**: `deimObliqProj_eq_deimProj`, `deim_error_bound`,
  `deim_error_bound_greedy`, `deim_greedy_inv_norm_le`, `deim_error_bound_greedy_crude`,
  `deim_srrqr_inv_norm_le`, `deim_srrqr_inv_norm_le_sub`, `deim_error_bound_srrqr`.
- **Non-vacuity and sharpness witnesses**: `pod_optimality_and_energy_witness_fin_two`,
  `deim_greedy_and_srrqr_witness_fin_three`.

## Formalization notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_11404

/-! ### 1. Centered Snapshot Matrix and Squared Frobenius Norm -/

section SnapshotAndFrobenius

/-- Centered snapshot matrix assembling `M` state snapshots in `ℝ^N` shifted by an offset vector
`uOS`, with `(i, j)` entry `snaps j i - uOS i`. -/
def centeredSnapshotMatrix {N M : ℕ} (uOS : Fin N → ℝ) (snaps : Fin M → Fin N → ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦ snaps j i - uOS i

/-- Unfolded definition of `centeredSnapshotMatrix`. -/
theorem centeredSnapshotMatrix_def {N M : ℕ} (uOS : Fin N → ℝ) (snaps : Fin M → Fin N → ℝ) :
    centeredSnapshotMatrix uOS snaps = Matrix.of fun i j ↦ snaps j i - uOS i := by rfl

/-- Entrywise evaluation of `centeredSnapshotMatrix`. -/
@[simp, grind =]
theorem centeredSnapshotMatrix_apply {N M : ℕ} (uOS : Fin N → ℝ) (snaps : Fin M → Fin N → ℝ)
    (i : Fin N) (j : Fin M) : centeredSnapshotMatrix uOS snaps i j = snaps j i - uOS i := by rfl

/-- Squared Frobenius norm `∑ i, ∑ j, A i j ^ 2` of a real matrix `A`. -/
def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 2

/-- Unfolded definition of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNormSq A = ∑ i, ∑ j, A i j ^ 2 := by rfl

/-- Nonnegativity of `frobeniusNormSq`. -/
theorem frobeniusNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Definiteness `frobeniusNormSq A = 0 ↔ A = 0`. -/
theorem frobeniusNormSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} :
    frobeniusNormSq A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ by simp [frobeniusNormSq_def]⟩
  rw [frobeniusNormSq_def] at h; ext i j
  have hi : ∑ c, A i c ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h i
      (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j
    (Finset.mem_univ j))

/-- Trace characterization `frobeniusNormSq A = (Aᵀ * A).trace`. -/
theorem frobeniusNormSq_eq_trace {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNormSq A = (Aᵀ * A).trace := by
  rw [frobeniusNormSq_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

open scoped Matrix.Norms.Frobenius in
/-- Bridge identifying `frobeniusNormSq A` with the squared Mathlib/TauCeti Frobenius norm
`‖A‖ ^ 2`. -/
theorem frobeniusNormSq_eq_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : frobeniusNormSq A = ‖A‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, frobeniusNormSq_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [sq]

/-- Orthogonal projection residual identity: for any matrix `Φ` with Euclidean-orthonormal columns,
`‖E - Φ Φᵀ E‖_F^2 = ‖E‖_F^2 - tr(Φᵀ E Eᵀ Φ)`. -/
theorem frobeniusNormSq_proj_residual_eq {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq r] {Φ : Matrix m r ℝ}
    (hΦ : Matrix.IsQOrthonormal (1 : Matrix m m ℝ) Φ) (E : Matrix m n ℝ) :
    frobeniusNormSq (E - Φ * Φᵀ * E) = frobeniusNormSq E - (Φᵀ * E * Eᵀ * Φ).trace := by
  have hΦtΦ : Φᵀ * Φ = 1 := by
    simpa only [Matrix.mul_one] using (Matrix.isQOrthonormal_def 1 Φ).mp hΦ
  let P : Matrix m m ℝ := Φ * Φᵀ
  have hP2 : P * P = P := by
    calc P * P = Φ * (Φᵀ * Φ) * Φᵀ := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hΦtΦ, Matrix.mul_one]
  have h1P : (1 - P)ᵀ * (1 - P) = 1 - P := by
    rw [Matrix.transpose_sub, Matrix.transpose_one,
      show Pᵀ = P by simp [P, Matrix.transpose_mul], Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hP2]; abel
  have htr : (Eᵀ * P * E).trace = (Φᵀ * E * Eᵀ * Φ).trace := by
    calc (Eᵀ * P * E).trace = ((Eᵀ * Φ) * (Φᵀ * E)).trace := by simp only [P, Matrix.mul_assoc]
      _ = ((Φᵀ * E) * (Eᵀ * Φ)).trace := Matrix.trace_mul_comm _ _
      _ = (Φᵀ * E * Eᵀ * Φ).trace := by simp only [Matrix.mul_assoc]
  rw [show E - Φ * Φᵀ * E = (1 - P) * E by rw [Matrix.sub_mul, Matrix.one_mul],
    frobeniusNormSq_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc Eᵀ (1 - P)ᵀ,
    ← Matrix.mul_assoc (1 - P)ᵀ (1 - P) E, h1P, ← Matrix.mul_assoc Eᵀ (1 - P) E, Matrix.mul_sub,
    Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub, ← frobeniusNormSq_eq_trace, htr]

end SnapshotAndFrobenius

/-! ### 2. POD Basis, Tail-Sum Identity, Frobenius Optimality, and Orthogonal Invariance -/

section PodOptimality

private lemma isQOrthonormal_of_isOrthonormalCols {N p : ℕ} {U : Matrix (Fin N) (Fin p) ℝ}
    (hU : U.IsOrthonormalCols) : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) U := by
  rw [Matrix.isQOrthonormal_def, Matrix.mul_one]; exact Matrix.isOrthonormalCols_iff.mp hU

private lemma isQOrthonormal_submatrix_castLE {N p r : ℕ} (hr : r ≤ p)
    {U : Matrix (Fin N) (Fin p) ℝ}
    (hU : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) U) :
    Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) (U.submatrix id (Fin.castLE hr)) := by
  have hUtU : Uᵀ * U = 1 := by
    simpa only [Matrix.mul_one] using (Matrix.isQOrthonormal_def 1 U).mp hU
  rw [Matrix.isQOrthonormal_def, Matrix.mul_one]; ext a b
  have hab := congrFun (congrFun hUtU (Fin.castLE hr a)) (Fin.castLE hr b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hr).eq_iff] using hab

private lemma qNormSq_one_transpose_mulVec_le {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r] {Φ : Matrix m r ℝ}
    (hΦ : Matrix.IsQOrthonormal (1 : Matrix m m ℝ) Φ) (u : m → ℝ) :
    Matrix.qNormSq 1 (Φᵀ *ᵥ u) ≤ Matrix.qNormSq 1 u := by
  have h := pow_le_pow_left₀ (Matrix.qNorm_nonneg 1 _) (qNorm_one_transpose_mulVec_le hΦ u) 2
  rwa [Matrix.qNorm_sq (Matrix.PosDef.one (n := r) (R := ℝ)).posSemidef,
    Matrix.qNorm_sq (Matrix.PosDef.one (n := m) (R := ℝ)).posSemidef] at h

private lemma qNormSq_one_col_eq_one {m r : Type*} [Fintype m]
    [DecidableEq m] [DecidableEq r] {Φ : Matrix m r ℝ}
    (hΦ : Matrix.IsQOrthonormal (1 : Matrix m m ℝ) Φ) (j : r) :
    Matrix.qNormSq 1 (fun i ↦ Φ i j) = 1 := by
  have hΦtΦ : Φᵀ * Φ = 1 := by
    simpa only [Matrix.mul_one] using (Matrix.isQOrthonormal_def 1 Φ).mp hΦ
  simpa only [Matrix.qNormSq_one, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.one_apply_eq] using congrFun (congrFun hΦtΦ j) j

/-- Leading `r`-column POD reduced basis matrix extracted from the canonical ordered thin SVD of
a snapshot matrix `E : Matrix (Fin N) (Fin M) ℝ` (`r ≤ min N M`). -/
noncomputable def podBasis {N M r : ℕ} (hr : r ≤ min N M) (E : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin r) ℝ :=
  (Matrix.canonicalThinSVD E).U.submatrix id (Fin.castLE hr)

/-- Unfolded definition of `podBasis`. -/
theorem podBasis_def {N M r : ℕ} (hr : r ≤ min N M) (E : Matrix (Fin N) (Fin M) ℝ) :
    podBasis hr E = (Matrix.canonicalThinSVD E).U.submatrix id (Fin.castLE hr) := by rfl

/-- Entrywise evaluation of `podBasis`. -/
@[simp, grind =]
theorem podBasis_apply {N M r : ℕ} (hr : r ≤ min N M) (E : Matrix (Fin N) (Fin M) ℝ)
    (i : Fin N) (j : Fin r) :
    podBasis hr E i j = (Matrix.canonicalThinSVD E).U i (Fin.castLE hr j) := by rfl

/-- The POD basis matrix `podBasis hr E` has Euclidean-orthonormal columns. -/
theorem podBasis_isQOrthonormal {N M r : ℕ} (hr : r ≤ min N M) (E : Matrix (Fin N) (Fin M) ℝ) :
    Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) (podBasis hr E) :=
  isQOrthonormal_submatrix_castLE hr
    (isQOrthonormal_of_isOrthonormalCols (Matrix.isOrderedThinSVD_canonicalThinSVD E).1.1)

private lemma trace_proj_gram_eq_sum {N M p r : ℕ} {D : Matrix.CompactSVD N M p}
    {E : Matrix (Fin N) (Fin M) ℝ} (hD : D.IsCompactSVD E) (Φ : Matrix (Fin N) (Fin r) ℝ) :
    (Φᵀ * E * Eᵀ * Φ).trace =
      ∑ k : Fin p, D.s k ^ 2 * ∑ j : Fin r, (D.Uᵀ * Φ) k j ^ 2 := by
  have hEET : E * Eᵀ = D.U * Matrix.diagonal (fun k ↦ D.s k ^ 2) * D.Uᵀ := by
    rw [hD.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc D.U * Matrix.diagonal D.s * D.Vᵀ * (D.V * (Matrix.diagonal D.s * D.Uᵀ))
        = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) * Matrix.diagonal D.s * D.Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.U * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Uᵀ := by
            rw [Matrix.isOrthonormalCols_iff.mp hD.2.1, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = D.U * Matrix.diagonal (fun k ↦ D.s k ^ 2) * D.Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 3; funext k; exact (sq (D.s k)).symm
  have hgram : Φᵀ * E * Eᵀ * Φ =
      (D.Uᵀ * Φ)ᵀ * (Matrix.diagonal (fun k ↦ D.s k ^ 2) * (D.Uᵀ * Φ)) := by
    calc Φᵀ * E * Eᵀ * Φ = Φᵀ * (E * Eᵀ) * Φ := by simp only [Matrix.mul_assoc]
      _ = Φᵀ * (D.U * Matrix.diagonal (fun k ↦ D.s k ^ 2) * D.Uᵀ) * Φ := by rw [hEET]
      _ = _ := by simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hgram, Matrix.trace_mul_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.diagonal_mul, Matrix.transpose_apply]; ring

/-- Exact POD projection error tail-sum identity for any ordered thin SVD `D` of `E`:
`‖E - Φ Φᵀ E‖_F^2 = ∑_{k ≥ r} σ_k^2` where `Φ` consists of the leading `r` columns of `D.U`. -/
theorem pod_projError_eq_tail_sum_sq {N M r : ℕ} (hr : r ≤ min N M)
    {D : Matrix.CompactSVD N M (min N M)} {E : Matrix (Fin N) (Fin M) ℝ}
    (hD : D.IsOrderedThinSVD E) :
    let Φ : Matrix (Fin N) (Fin r) ℝ := D.U.submatrix id (Fin.castLE hr)
    frobeniusNormSq (E - Φ * Φᵀ * E) =
      ∑ k : Fin (min N M), if r ≤ k.1 then D.s k ^ 2 else 0 := by
  dsimp only
  set Φ : Matrix (Fin N) (Fin r) ℝ := D.U.submatrix id (Fin.castLE hr)
  have hΦ := isQOrthonormal_submatrix_castLE hr (isQOrthonormal_of_isOrthonormalCols hD.1.1)
  have hUtU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.1
  have hW : ∀ (k : Fin (min N M)) (j : Fin r),
      (D.Uᵀ * Φ) k j = if k = Fin.castLE hr j then 1 else 0 := fun k j ↦ by
    simpa only [Φ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] using congrFun (congrFun hUtU k) (Fin.castLE hr j)
  have hweight : ∀ k : Fin (min N M),
      ∑ j : Fin r, (D.Uᵀ * Φ) k j ^ 2 = if k.1 < r then 1 else 0 := fun k ↦ by
    simp_rw [hW]
    by_cases hk : k.1 < r
    · rw [ite_eq_left hk, Finset.sum_eq_single (⟨k.1, hk⟩ : Fin r)]
      · simp
      · intro j _ hj; simp [show k ≠ Fin.castLE hr j from
          fun heq ↦ hj (Fin.ext (congrArg Fin.val heq).symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hk]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [show k ≠ Fin.castLE hr j from fun heq ↦ hk (heq ▸ j.2)]
  rw [frobeniusNormSq_proj_residual_eq hΦ, frobeniusNormSq_def, ← hD.1.sum_sq_eq_sum_sq_entries,
    trace_proj_gram_eq_sum hD.1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hweight k]
  by_cases hk : k.1 < r <;> [simp [hk, not_le.mpr hk]; simp [hk, not_lt.mp hk]]

/-- Exact POD projection error tail-sum identity for `podBasis hr E`. -/
theorem podBasis_projError_eq_tail_sum_sq {N M r : ℕ} (hr : r ≤ min N M)
    (E : Matrix (Fin N) (Fin M) ℝ) :
    frobeniusNormSq (E - podBasis hr E * (podBasis hr E)ᵀ * E) =
      ∑ k : Fin (min N M), if r ≤ k.1 then (Matrix.canonicalThinSVD E).s k ^ 2 else 0 :=
  pod_projError_eq_tail_sum_sq hr (Matrix.isOrderedThinSVD_canonicalThinSVD E)

private lemma sum_mul_le_sum_prefix_of_antitone {n r : ℕ} (hr : r ≤ n) {a w : Fin n → ℝ}
    (ha_anti : Antitone a) (ha_nn : ∀ k, 0 ≤ a k)
    (hw_nn : ∀ k, 0 ≤ w k) (hw_le : ∀ k, w k ≤ 1) (hw_sum : ∑ k, w k ≤ r) :
    ∑ k : Fin n, a k * w k ≤ ∑ k : Fin n, if k.1 < r then a k else 0 := by
  by_cases hreq : r = n
  · subst hreq
    exact Finset.sum_le_sum fun k _ ↦ by
      rw [ite_eq_left k.2]; exact mul_le_of_le_one_right (ha_nn k) (hw_le k)
  · have hrlt : r < n := lt_of_le_of_ne hr hreq
    let c : ℝ := a ⟨r, hrlt⟩
    let t : Fin n → ℝ := fun k ↦ if k.1 < r then 1 else 0
    have ht_sum : ∑ k : Fin n, t k = (r : ℝ) := by
      have hfilt : ∑ k : Fin n, t k =
          ((Finset.univ.filter fun k : Fin n ↦ k.1 < r).card : ℝ) := by
        simp [t, Finset.sum_boole]
      rw [hfilt, Fin.card_filter_val_lt, min_eq_right hr]
    have hsum1 : ∑ k : Fin n, (a k - c) * (w k - t k) ≤ 0 := Finset.sum_nonpos fun k _ ↦ by
      by_cases hk : k.1 < r
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (ha_anti (Fin.le_def.mpr hk.le)))
          (by simp only [t, ite_eq_left hk]; linarith [hw_le k])
      · exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (ha_anti (Fin.le_def.mpr (not_lt.mp hk))))
          (by simp only [t, ite_eq_right hk]; linarith [hw_nn k])
    have hsum2 : c * ∑ k : Fin n, (w k - t k) ≤ 0 := by
      rw [Finset.sum_sub_distrib, ht_sum]
      exact mul_nonpos_of_nonneg_of_nonpos (ha_nn ⟨r, hrlt⟩) (sub_nonpos.mpr hw_sum)
    have hsplit : ∑ k : Fin n, a k * w k - ∑ k : Fin n, a k * t k =
        ∑ k : Fin n, (a k - c) * (w k - t k) + c * ∑ k : Fin n, (w k - t k) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have htrhs : ∑ k : Fin n, a k * t k = ∑ k : Fin n, if k.1 < r then a k else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k.1 < r <;> simp [t, hk]
    linarith

/-- **POD Frobenius optimality**: among all matrices `Φ : Matrix (Fin N) (Fin r) ℝ` with
Euclidean-orthonormal columns, `podBasis hr E` minimizes the squared Frobenius projection error
`‖E - Φ Φᵀ E‖_F^2`. -/
theorem pod_frobenius_optimal {N M r : ℕ} (hr : r ≤ min N M) (E : Matrix (Fin N) (Fin M) ℝ)
    {Φ : Matrix (Fin N) (Fin r) ℝ} (hΦ : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) Φ) :
    frobeniusNormSq (E - podBasis hr E * (podBasis hr E)ᵀ * E) ≤
      frobeniusNormSq (E - Φ * Φᵀ * E) := by
  let D := Matrix.canonicalThinSVD E
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD E
  have hDU := isQOrthonormal_of_isOrthonormalCols hD.1.1
  let w : Fin (min N M) → ℝ := fun k ↦ ∑ j : Fin r, (D.Uᵀ * Φ) k j ^ 2
  have hw_le : ∀ k, w k ≤ 1 := fun k ↦ by
    have hcol : Matrix.qNormSq 1 (Φᵀ *ᵥ fun i ↦ D.U i k) = w k := by
      rw [Matrix.qNormSq_one, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (Φᵀ *ᵥ fun i ↦ D.U i k) j = (D.Uᵀ * Φ) k j by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _, sq]
    have hle := qNormSq_one_transpose_mulVec_le hΦ (fun i ↦ D.U i k)
    rwa [hcol, qNormSq_one_col_eq_one hDU k] at hle
  have hw_sum : ∑ k, w k ≤ r := by
    rw [show ∑ k : Fin (min N M), w k = ∑ j : Fin r, ∑ k : Fin (min N M), (D.Uᵀ * Φ) k j ^ 2 from
      Finset.sum_comm]
    calc ∑ j : Fin r, ∑ k : Fin (min N M), (D.Uᵀ * Φ) k j ^ 2
        ≤ ∑ _j : Fin r, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          have hvec : Matrix.qNormSq 1 (D.Uᵀ *ᵥ fun i ↦ Φ i j) =
              ∑ k : Fin (min N M), (D.Uᵀ * Φ) k j ^ 2 := by
            rw [Matrix.qNormSq_one, dotProduct]
            exact Finset.sum_congr rfl fun k _ ↦ by
              rw [show (D.Uᵀ *ᵥ fun i ↦ Φ i j) k = (D.Uᵀ * Φ) k j from rfl, sq]
          have hle := qNormSq_one_transpose_mulVec_le hDU (fun i ↦ Φ i j)
          rwa [hvec, qNormSq_one_col_eq_one hΦ j] at hle
      _ = r := by simp
  have hkyfan := sum_mul_le_sum_prefix_of_antitone hr
    (fun a b hab ↦ pow_le_pow_left₀ (hD.1.2.2.1 b) (hD.2 hab) 2)
    (fun _ ↦ sq_nonneg _) (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hw_le hw_sum
  rw [podBasis_projError_eq_tail_sum_sq hr E, frobeniusNormSq_proj_residual_eq hΦ,
    frobeniusNormSq_def, ← hD.1.sum_sq_eq_sum_sq_entries, trace_proj_gram_eq_sum hD.1]
  have hsplit : ∑ k : Fin (min N M), D.s k ^ 2 =
      (∑ k : Fin (min N M), if k.1 < r then D.s k ^ 2 else 0) +
      (∑ k : Fin (min N M), if r ≤ k.1 then D.s k ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk : k.1 < r <;> [simp [hk, not_le.mpr hk]; simp [hk, not_lt.mp hk]]
  linarith

/-- Right-orthogonal invariance of the orthogonal projector `Φ * Φᵀ`: post-multiplying `Φ` by any
orthogonal matrix `Q ∈ O(r)` leaves `Φ * Φᵀ` unchanged. -/
theorem mul_transpose_mul_orthogonal {m r : Type*} [Fintype r] [DecidableEq r]
    (Φ : Matrix m r ℝ) {Q : Matrix r r ℝ} (hQ : Q ∈ Matrix.orthogonalGroup r ℝ) :
    (Φ * Q) * (Φ * Q)ᵀ = Φ * Φᵀ := by
  calc (Φ * Q) * (Φ * Q)ᵀ = Φ * (Q * Qᵀ) * Φᵀ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Φ * Φᵀ := by rw [(Matrix.mem_orthogonalGroup_iff r ℝ).mp hQ, Matrix.mul_one]

/-- Post-multiplying an orthonormal-column basis `Φ` by an orthogonal matrix `Q ∈ O(r)` preserves
Euclidean column orthonormality. -/
theorem isQOrthonormal_mul_orthogonal {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r] {Φ : Matrix m r ℝ}
    (hΦ : Matrix.IsQOrthonormal (1 : Matrix m m ℝ) Φ)
    {Q : Matrix r r ℝ} (hQ : Q ∈ Matrix.orthogonalGroup r ℝ) :
    Matrix.IsQOrthonormal (1 : Matrix m m ℝ) (Φ * Q) := by
  rw [Matrix.isQOrthonormal_def, Matrix.transpose_mul]
  calc Qᵀ * Φᵀ * (1 : Matrix m m ℝ) * (Φ * Q) = Qᵀ * (Φᵀ * (1 : Matrix m m ℝ) * Φ) * Q := by
        simp only [Matrix.mul_assoc]
    _ = Qᵀ * Q := by rw [(Matrix.isQOrthonormal_def 1 Φ).mp hΦ, Matrix.mul_one]
    _ = 1 := (Matrix.mem_orthogonalGroup_iff' r ℝ).mp hQ

/-- Right-orthogonal invariance of the POD Frobenius projection objective: post-multiplying `Φ` by
any orthogonal matrix `Q ∈ O(r)` leaves `‖E - Φ Φᵀ E‖_F^2` unchanged. -/
theorem frobeniusNormSq_proj_mul_orthogonal {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (E : Matrix m n ℝ) (Φ : Matrix m r ℝ) {Q : Matrix r r ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup r ℝ) :
    frobeniusNormSq (E - (Φ * Q) * (Φ * Q)ᵀ * E) = frobeniusNormSq (E - Φ * Φᵀ * E) := by
  rw [mul_transpose_mul_orthogonal Φ hQ]

end PodOptimality

/-! ### 3. POD Singular-Value Energy Criterion -/

section PodEnergyCriterion

/-- Cumulative singular-value energy ratio `(∑_{k < r} σ_k) / (∑_k σ_k)` of a snapshot matrix `E`
at truncation rank `r`. -/
noncomputable def podEnergyRatio {N M : ℕ} (E : Matrix (Fin N) (Fin M) ℝ) (r : ℕ) : ℝ :=
  (∑ k : Fin (min N M), if k.1 < r then (Matrix.canonicalThinSVD E).s k else 0) /
    (∑ k : Fin (min N M), (Matrix.canonicalThinSVD E).s k)

/-- Unfolded definition of `podEnergyRatio`. -/
theorem podEnergyRatio_def {N M : ℕ} (E : Matrix (Fin N) (Fin M) ℝ) (r : ℕ) :
    podEnergyRatio E r =
      (∑ k : Fin (min N M), if k.1 < r then (Matrix.canonicalThinSVD E).s k else 0) /
        (∑ k : Fin (min N M), (Matrix.canonicalThinSVD E).s k) := by rfl

/-- SVD-choice independence: `podEnergyRatio E r` agrees with the cumulative ratio computed from
any ordered thin SVD `D` of `E`. -/
theorem podEnergyRatio_eq_of_isOrderedThinSVD {N M : ℕ} {D : Matrix.CompactSVD N M (min N M)}
    {E : Matrix (Fin N) (Fin M) ℝ} (hD : D.IsOrderedThinSVD E) (r : ℕ) :
    podEnergyRatio E r =
      (∑ k : Fin (min N M), if k.1 < r then D.s k else 0) / ∑ k : Fin (min N M), D.s k := by
  rw [podEnergyRatio_def, (Matrix.isOrderedThinSVD_canonicalThinSVD E).singularValues_unique hD]

/-- Nonnegativity of `podEnergyRatio E r`. -/
theorem podEnergyRatio_nonneg {N M : ℕ} (E : Matrix (Fin N) (Fin M) ℝ) (r : ℕ) :
    0 ≤ podEnergyRatio E r := by
  have hnn := (Matrix.isOrderedThinSVD_canonicalThinSVD E).1.2.2.1
  rw [podEnergyRatio_def]
  exact div_nonneg (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hnn k; exact le_rfl])
    (Finset.sum_nonneg fun k _ ↦ hnn k)

/-- Zero-rank energy ratio vanishes: `podEnergyRatio E 0 = 0`. -/
@[simp, grind =]
theorem podEnergyRatio_zero {N M : ℕ} (E : Matrix (Fin N) (Fin M) ℝ) :
    podEnergyRatio E 0 = 0 := by simp [podEnergyRatio_def]

/-- Monotonicity of `podEnergyRatio E r` in the truncation rank `r`. -/
theorem podEnergyRatio_mono {N M : ℕ} (E : Matrix (Fin N) (Fin M) ℝ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    podEnergyRatio E r₁ ≤ podEnergyRatio E r₂ := by
  have hnn := (Matrix.isOrderedThinSVD_canonicalThinSVD E).1.2.2.1
  rw [podEnergyRatio_def, podEnergyRatio_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ ?_)
    (Finset.sum_nonneg fun k _ ↦ hnn k)
  by_cases h1 : k.1 < r₁
  · rw [ite_eq_left h1, ite_eq_left (lt_of_lt_of_le h1 h)]
  · rw [ite_eq_right h1]; split_ifs <;> [exact hnn k; exact le_rfl]

/-- Upper bound `podEnergyRatio E r ≤ 1` for every snapshot matrix `E` and rank `r`. -/
theorem podEnergyRatio_le_one {N M : ℕ} (E : Matrix (Fin N) (Fin M) ℝ) (r : ℕ) :
    podEnergyRatio E r ≤ 1 := by
  have hnn := (Matrix.isOrderedThinSVD_canonicalThinSVD E).1.2.2.1
  rw [podEnergyRatio_def]
  exact div_le_one_of_le₀
    (Finset.sum_le_sum fun k _ ↦ by split_ifs <;> [exact le_rfl; exact hnn k])
    (Finset.sum_nonneg fun k _ ↦ hnn k)

/-- Full-rank energy saturation: if `E ≠ 0` and `min N M ≤ r`, then `podEnergyRatio E r = 1`. -/
theorem podEnergyRatio_eq_one_of_ge {N M : ℕ} {E : Matrix (Fin N) (Fin M) ℝ} (hE : E ≠ 0)
    {r : ℕ} (hr : min N M ≤ r) : podEnergyRatio E r = 1 := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD E
  have hnn := hD.1.2.2.1
  have hpos : 0 < ∑ k : Fin (min N M), (Matrix.canonicalThinSVD E).s k := by
    have hsq_pos : 0 < ∑ k : Fin (min N M), (Matrix.canonicalThinSVD E).s k ^ 2 := by
      rw [hD.1.sum_sq_eq_sum_sq_entries, ← frobeniusNormSq_def]
      exact lt_of_le_of_ne (frobeniusNormSq_nonneg E)
        (Ne.symm (mt frobeniusNormSq_eq_zero_iff.mp hE))
    by_contra hle
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k).mp
      (le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun k _ ↦ hnn k))
    have hsq0 : ∑ k : Fin (min N M), (Matrix.canonicalThinSVD E).s k ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hzero k (Finset.mem_univ k), zero_pow two_ne_zero]
    linarith
  rw [podEnergyRatio_def, Finset.sum_congr rfl fun k _ ↦ ite_eq_left (lt_of_lt_of_le k.2 hr),
    div_self hpos.ne']

/-- **Existence and minimality of the POD truncation rank**: for any nonzero snapshot matrix `E`
and energy threshold `0 < ε ≤ 1`, there exists a unique minimum rank `1 ≤ r ≤ min N M` achieving
`ε ≤ podEnergyRatio E r`. -/
theorem exists_min_podRank {N M : ℕ} {E : Matrix (Fin N) (Fin M) ℝ} (hE : E ≠ 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ min N M ∧ ε ≤ podEnergyRatio E r ∧
      ∀ r' < r, podEnergyRatio E r' < ε := by
  classical
  have hex : ∃ r : ℕ, ε ≤ podEnergyRatio E r :=
    ⟨min N M, by rw [podEnergyRatio_eq_one_of_ge hE le_rfl]; exact hε1⟩
  let r := Nat.find hex
  have hr_spec : ε ≤ podEnergyRatio E r := Nat.find_spec hex
  have hr_pos : 1 ≤ r := by
    by_contra h0; have hr0 : r = 0 := by omega
    rw [hr0, podEnergyRatio_zero] at hr_spec; linarith
  exact ⟨r, hr_pos, Nat.find_min' hex (by rw [podEnergyRatio_eq_one_of_ge hE le_rfl]; exact hε1),
    hr_spec, fun r' hr' ↦ not_le.mp (Nat.find_min hex hr')⟩

end PodEnergyCriterion

/-! ### 4. DEIM Oblique Projector Bridge and Projection Error Bound -/

section DeimBridge

private lemma pinv_eq_inv_of_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : IsUnit A) : A.pinv = A⁻¹ := by
  have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_of_isUnit hA
  have hmul : A.pinv * A = 1 := by
    rw [Matrix.pinv_eq_of_mulVec_injective hinj, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp
        ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hinj))]
  calc A.pinv = A.pinv * (A * A⁻¹) := by
        rw [Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.mul_one]
    _ = (A.pinv * A) * A⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = A⁻¹ := by rw [hmul, Matrix.one_mul]

/-- Square-case bridge: when `Z` and `U` have the same column index type `m` and `Zᵀ * U` is
invertible, `deimObliqProj U Z` coincides with `Matrix.deimProj U Z`. -/
theorem deimObliqProj_eq_deimProj {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {U Z : Matrix n m ℝ} (hInv : IsUnit (Zᵀ * U)) :
    deimObliqProj U Z = Matrix.deimProj U Z := by
  rw [deimObliqProj_def, Matrix.deimProj_def, pinv_eq_inv_of_isUnit hInv]

/-- **General square DEIM projection error bound**: for any Euclidean-orthonormal basis `U` and
sampling matrix `Z` with `1 ≤ m` and invertible `Zᵀ * U`,
`‖f - P f‖_2 ≤ ‖(Zᵀ U)⁻¹‖_2 * ‖(I - U Uᵀ) f‖_2`. -/
theorem deim_error_bound {N m : ℕ} (hm : 1 ≤ m) {U Z : Matrix (Fin N) (Fin m) ℝ}
    (hU : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) U)
    (hZ : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) Z)
    (hInv : IsUnit (Zᵀ * U)) (f : Fin N → ℝ) :
    Matrix.qNorm 1 (f - deimObliqProj U Z *ᵥ f) ≤
      ‖(Zᵀ * U)⁻¹‖ * Matrix.qNorm 1 ((1 - U * Uᵀ) *ᵥ f) := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simpa only [pinv_eq_inv_of_isUnit hInv, Matrix.qOrthProj_def, Matrix.mul_one] using
    qNorm_one_sub_deimObliqProj_le hU hZ (Matrix.mulVec_injective_of_isUnit hInv) f

/-- **Greedy DEIM projection error bound**: for any Euclidean-orthonormal basis
`U : Matrix (Fin N) (Fin m) ℝ` (`1 ≤ m`, `NeZero N`) and greedy DEIM selection matrix
`Z = Matrix.deimSelectionMatrix (Matrix.deimIndices U)`,
`‖f - P f‖_2 ≤ ‖(Zᵀ U)⁻¹‖_2 * ‖(I - U Uᵀ) f‖_2`. -/
theorem deim_error_bound_greedy {N m : ℕ} [NeZero N] (hm : 1 ≤ m)
    {U : Matrix (Fin N) (Fin m) ℝ}
    (hU : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) U) (f : Fin N → ℝ) :
    let Z : Matrix (Fin N) (Fin m) ℝ := Matrix.deimSelectionMatrix (Matrix.deimIndices U)
    Matrix.qNorm 1 (f - deimObliqProj U Z *ᵥ f) ≤
      ‖(Zᵀ * U)⁻¹‖ * Matrix.qNorm 1 ((1 - U * Uᵀ) *ᵥ f) := by
  dsimp only
  have hZ : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ)
      (Matrix.deimSelectionMatrix (Matrix.deimIndices U)) := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    exact Matrix.deimSelectionMatrix_transpose_mul_self
      (Matrix.deimIndices_injective (Matrix.mulVec_injective_iff.mp hU.mulVec_injective))
  exact deim_error_bound hm hU hZ
    (Matrix.isUnit_transpose_deimSelectionMatrix_mul_of_isQOrthonormal hU) f

end DeimBridge

/-! ### 5. Chaturantabut–Sorensen Greedy DEIM Crude Bound -/

section GreedyCrudeBound

private lemma qNorm_one_single {n : Type*} [Fintype n] [DecidableEq n] (i : n) :
    Matrix.qNorm (1 : Matrix n n ℝ) (Pi.single i (1 : ℝ)) = 1 := by
  rw [Matrix.qNorm_def, Matrix.qNormSq_one, dotProduct, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma isQOrthonormal_deimPrefixMatrix {N m k : ℕ} (hk : k ≤ m)
    {U : Matrix (Fin N) (Fin m) ℝ} (hU : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) U) :
    Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) (Matrix.deimPrefixMatrix U k hk) := by
  rw [show Matrix.deimPrefixMatrix U k hk = U.submatrix id (Fin.castLE hk) by
    ext i j; simp [Matrix.deimPrefixMatrix_apply]]
  exact isQOrthonormal_submatrix_castLE hk hU

private lemma one_le_l2_opNorm_inv_deimPrefix {N m k : ℕ} [NeZero N] (hk0 : 1 ≤ k) (hk : k ≤ m)
    {U : Matrix (Fin N) (Fin m) ℝ} (hU : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) U) :
    1 ≤ ‖((Matrix.deimSelectionMatrix (Matrix.deimIndicesPrefix U k hk))ᵀ *
      Matrix.deimPrefixMatrix U k hk)⁻¹‖ := by
  obtain ⟨hinj, hInv⟩ := Matrix.deimIndicesPrefix_injective_and_isUnit
    (Matrix.mulVec_injective_iff.mp hU.mulVec_injective) k hk
  set Zk := Matrix.deimSelectionMatrix (Matrix.deimIndicesPrefix U k hk)
  set Uk := Matrix.deimPrefixMatrix U k hk
  set Mk := Zkᵀ * Uk
  have hZk : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) Zk := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    exact Matrix.deimSelectionMatrix_transpose_mul_self hinj
  let e0 : Fin k → ℝ := Pi.single (⟨0, hk0⟩ : Fin k) (1 : ℝ)
  have he0 : Matrix.qNorm (1 : Matrix (Fin k) (Fin k) ℝ) e0 = 1 :=
    qNorm_one_single (⟨0, hk0⟩ : Fin k)
  have hMke0 : Matrix.qNorm 1 (Mk *ᵥ e0) ≤ 1 := by
    rw [show Mk *ᵥ e0 = Zkᵀ *ᵥ (Uk *ᵥ e0) by rw [Matrix.mulVec_mulVec]]
    exact (qNorm_one_transpose_mulVec_le hZk _).trans_eq
      (by rw [qNorm_one_mulVec_eq (isQOrthonormal_deimPrefixMatrix hk hU) e0, he0])
  have hbound := qNorm_one_mulVec_le_l2OpNorm Mk⁻¹ (Mk *ᵥ e0)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mk ((Matrix.isUnit_iff_isUnit_det Mk).mp hInv),
    Matrix.one_mulVec, he0] at hbound
  exact hbound.trans (mul_le_of_le_one_right (norm_nonneg Mk⁻¹) hMke0)

private lemma deim_greedy_base_inv_norm_eq {N m : ℕ} [NeZero N] (hm : 1 ≤ m)
    {U : Matrix (Fin N) (Fin m) ℝ} (hU : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) U) :
    ‖((Matrix.deimSelectionMatrix (Matrix.deimIndicesPrefix U 1 hm))ᵀ *
      Matrix.deimPrefixMatrix U 1 hm)⁻¹‖ =
      (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ |U i ⟨0, hm⟩|))⁻¹ := by
  have hInv := (Matrix.deimIndicesPrefix_injective_and_isUnit
    (Matrix.mulVec_injective_iff.mp hU.mulVec_injective) 1 hm).2
  set p1 := Matrix.deimIndicesPrefix U 1 hm
  set M1 := (Matrix.deimSelectionMatrix p1)ᵀ * Matrix.deimPrefixMatrix U 1 hm
  let r0 := Matrix.deimResidual (Matrix.deimPrefixMatrix U 0 (Nat.zero_le m))
    (Matrix.deimIndicesPrefix U 0 (Nat.zero_le m)) (fun i ↦ U i ⟨0, hm⟩)
  have hr0 : ∀ i : Fin N, r0 i = U i ⟨0, hm⟩ := fun i ↦ by simp [r0, Matrix.deimResidual_def]
  have hp1_0 : p1 0 = Matrix.deimArgmax r0 := by
    change Matrix.deimIndicesPrefix U 1 hm (Fin.last 0) = Matrix.deimArgmax r0
    rw [Matrix.deimIndicesPrefix_succ, Matrix.deimGreedyStep_def, Fin.snoc_last]
  set α : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ |U i ⟨0, hm⟩|)
  have habs_eq : |U (p1 0) ⟨0, hm⟩| = α :=
    le_antisymm (Finset.le_sup' (fun i : Fin N ↦ |U i ⟨0, hm⟩|) (Finset.mem_univ (p1 0)))
      (Finset.sup'_le _ _ fun i _ ↦ by
        rw [← hr0 i, hp1_0, ← hr0 (Matrix.deimArgmax r0)]; exact Matrix.le_abs_deimArgmax r0 i)
  have hM1_eq : M1 = Matrix.of fun _ _ ↦ U (p1 0) ⟨0, hm⟩ := by
    ext a b; fin_cases a; fin_cases b; simp [M1, Matrix.transpose_deimSelectionMatrix_mul]; rfl
  have hu_ne : U (p1 0) ⟨0, hm⟩ ≠ 0 := fun h0 ↦ by
    have hdet := (Matrix.isUnit_iff_isUnit_det M1).mp hInv
    rw [hM1_eq, Matrix.det_unique] at hdet; simp [h0] at hdet
  have hM1_inv : M1⁻¹ = Matrix.of fun _ _ ↦ (U (p1 0) ⟨0, hm⟩)⁻¹ :=
    Matrix.inv_eq_right_inv (by
      rw [hM1_eq]; ext a b; fin_cases a; fin_cases b
      simp [Matrix.mul_apply, mul_inv_cancel₀ hu_ne])
  have hact : ∀ x : Fin 1 → ℝ, Matrix.qNorm 1 (M1⁻¹ *ᵥ x) = α⁻¹ * Matrix.qNorm 1 x := fun x ↦ by
    rw [show M1⁻¹ *ᵥ x = (U (p1 0) ⟨0, hm⟩)⁻¹ • x by
      ext a; fin_cases a; simp [hM1_inv, Matrix.mulVec, dotProduct],
      Matrix.qNorm_smul, abs_inv, habs_eq]
  rw [← qOpNorm_one_eq_l2_opNorm]
  refine le_antisymm (Matrix.qOpNorm_le_of_forall_le (inv_nonneg.mpr (habs_eq ▸ abs_nonneg _))
    fun x ↦ (hact x).le) ?_
  have h1 := Matrix.qNorm_mulVec_le_qOpNorm (Matrix.PosDef.one (n := Fin 1) (R := ℝ)) M1⁻¹
    (fun _ ↦ 1)
  have hq1 : Matrix.qNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) = 1 := by
    simp [Matrix.qNorm_def, Matrix.qNormSq_one, dotProduct]
  rwa [hact, hq1, mul_one, mul_one] at h1

private lemma fromBlocks_mul_schurInv_eq_one {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsUnit A) (B : Matrix (Fin k) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin k) ℝ)
    (D : Matrix (Fin 1) (Fin 1) ℝ) {s : ℝ} (hs : s ≠ 0)
    (hschur : D - C * A⁻¹ * B = Matrix.of fun _ _ ↦ s) :
    let vLeft : Fin k ⊕ Fin 1 → ℝ := Sum.elim (-(A⁻¹ *ᵥ fun i ↦ B i 0)) (fun _ ↦ 1)
    let vRight : Fin k ⊕ Fin 1 → ℝ := Sum.elim (-((A⁻¹)ᵀ *ᵥ fun j ↦ C 0 j)) (fun _ ↦ 1)
    Matrix.fromBlocks A B C D *
      (Matrix.fromBlocks A⁻¹ 0 0 0 + s⁻¹ • Matrix.vecMulVec vLeft vRight) = 1 := by
  dsimp only
  let c : Fin k → ℝ := A⁻¹ *ᵥ fun i ↦ B i 0
  let vLeft : Fin k ⊕ Fin 1 → ℝ := Sum.elim (-c) (fun _ ↦ 1)
  let vRight : Fin k ⊕ Fin 1 → ℝ := Sum.elim (-((A⁻¹)ᵀ *ᵥ fun j ↦ C 0 j)) (fun _ ↦ 1)
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hMv : Matrix.fromBlocks A B C D *ᵥ vLeft = Sum.elim (0 : Fin k → ℝ) (fun _ ↦ s) := by
    ext (i | i)
    · have hAc : (A *ᵥ c) i = B i 0 := by
        rw [show A *ᵥ c = (A * A⁻¹) *ᵥ (fun j ↦ B j 0) by rw [Matrix.mulVec_mulVec],
          hAAinv, Matrix.one_mulVec]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, vLeft, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Pi.neg_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, mul_one, mul_neg, Finset.sum_neg_distrib,
        Pi.zero_apply]
      change -(A *ᵥ c) i + B i 0 = 0; rw [hAc, neg_add_cancel]
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      have hs0 : D 0 0 - (C * A⁻¹ * B) 0 0 = s := by simpa using congrFun (congrFun hschur 0) 0
      have hCc : (C *ᵥ c) 0 = (C * A⁻¹ * B) 0 0 := by
        rw [show C *ᵥ c = (C * A⁻¹) *ᵥ (fun j ↦ B j 0) by rw [Matrix.mulVec_mulVec]]; rfl
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, vLeft, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Pi.neg_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, mul_one, mul_neg, Finset.sum_neg_distrib]
      change -(C *ᵥ c) 0 + D 0 0 = s; linarith
  have hMvec : Matrix.fromBlocks A B C D * Matrix.vecMulVec vLeft vRight =
      Matrix.vecMulVec (Matrix.fromBlocks A B C D *ᵥ vLeft) vRight := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [Matrix.mul_add, Matrix.fromBlocks_multiply, hAAinv, Matrix.mul_smul, hMvec, hMv]
  simp only [Matrix.mul_zero, add_zero]
  ext (i | i) (j | j)
  · simp [vRight, Matrix.vecMulVec_apply, Matrix.one_apply]
  · simp [vRight, Matrix.vecMulVec_apply]
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.vecMulVec_apply, Sum.elim_inr, Sum.elim_inl, vRight, Pi.neg_apply, smul_eq_mul,
      Matrix.one_apply_ne Sum.inr_ne_inl, mul_neg, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    have htr : ((A⁻¹)ᵀ *ᵥ fun l ↦ C 0 l) j = (C * A⁻¹) 0 j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [htr, add_neg_cancel]
  · obtain rfl : i = 0 := Subsingleton.elim i 0; obtain rfl : j = 0 := Subsingleton.elim j 0
    simp [vRight, Matrix.vecMulVec_apply, inv_mul_cancel₀ hs]

private lemma l2_opNorm_submatrix_schurInv_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (s : ℝ) (vLeft vRight : Fin k ⊕ Fin 1 → ℝ) :
    ‖(Matrix.fromBlocks A 0 0 0 + s⁻¹ • Matrix.vecMulVec vLeft vRight).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm‖ ≤
      ‖A‖ + |s|⁻¹ * Matrix.qNorm 1 vLeft * Matrix.qNorm 1 vRight := by
  let Ablk : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℝ := Matrix.fromBlocks A 0 0 0
  let Nblk : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℝ :=
    Ablk + s⁻¹ • Matrix.vecMulVec vLeft vRight
  have hperm : ‖Nblk.submatrix finSumFinEquiv.symm finSumFinEquiv.symm‖ ≤ ‖Nblk‖ := by
    rw [← qOpNorm_one_eq_l2_opNorm]
    refine Matrix.qOpNorm_le_of_forall_le (norm_nonneg Nblk) fun x ↦ ?_
    let w : Fin k ⊕ Fin 1 → ℝ := x ∘ finSumFinEquiv
    have hw : Matrix.qNorm 1 w = Matrix.qNorm 1 x := by
      rw [Matrix.qNorm_def, Matrix.qNorm_def, Matrix.qNormSq_one, Matrix.qNormSq_one]
      congr 1; exact Equiv.sum_comp finSumFinEquiv fun i ↦ x i * x i
    have hact : Matrix.qNorm 1 ((Nblk.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) *ᵥ x) =
        Matrix.qNorm 1 (Nblk *ᵥ w) := by
      rw [Matrix.qNorm_def, Matrix.qNorm_def, Matrix.qNormSq_one, Matrix.qNormSq_one]; congr 1
      have hpt : ∀ y, ((Nblk.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) *ᵥ x)
          (finSumFinEquiv y) = (Nblk *ᵥ w) y := fun y ↦ by
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        exact (Equiv.sum_comp finSumFinEquiv _).symm.trans
          (Finset.sum_congr rfl fun z _ ↦ by simp [w])
      exact (Equiv.sum_comp finSumFinEquiv _).symm.trans
        (Finset.sum_congr rfl fun y _ ↦ by rw [hpt y])
    rw [hact, ← hw]; exact qNorm_one_mulVec_le_l2OpNorm Nblk w
  have hblk : ‖Ablk‖ ≤ ‖A‖ := by
    rw [← qOpNorm_one_eq_l2_opNorm]
    refine Matrix.qOpNorm_le_of_forall_le (norm_nonneg A) fun w ↦ ?_
    let w1 : Fin k → ℝ := fun i ↦ w (Sum.inl i)
    have hact : Matrix.qNorm 1 (Ablk *ᵥ w) = Matrix.qNorm 1 (A *ᵥ w1) := by
      rw [Matrix.qNorm_def, Matrix.qNorm_def, Matrix.qNormSq_one, Matrix.qNormSq_one, dotProduct,
        Fintype.sum_sum_type]; congr 1
      simp [Ablk, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, w1]
    have hw1 : Matrix.qNorm 1 w1 ≤ Matrix.qNorm 1 w := by
      rw [Matrix.qNorm_def, Matrix.qNorm_def, Matrix.qNormSq_one, Matrix.qNormSq_one]
      refine Real.sqrt_le_sqrt ?_; rw [dotProduct, dotProduct, Fintype.sum_sum_type]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ mul_self_nonneg (w (Sum.inr j))]
    rw [hact]
    exact (qNorm_one_mulVec_le_l2OpNorm A w1).trans (mul_le_mul_of_nonneg_left hw1 (norm_nonneg A))
  have hr1 : ‖Matrix.vecMulVec vLeft vRight‖ ≤ Matrix.qNorm 1 vLeft * Matrix.qNorm 1 vRight := by
    rw [← qOpNorm_one_eq_l2_opNorm]
    refine Matrix.qOpNorm_le_of_forall_le
      (mul_nonneg (Matrix.qNorm_nonneg 1 _) (Matrix.qNorm_nonneg 1 _)) fun w ↦ ?_
    have hact : Matrix.vecMulVec vLeft vRight *ᵥ w = (dotProduct vRight w) • vLeft := by
      ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
        smul_eq_mul]; simp_rw [mul_assoc]; rw [← Finset.mul_sum]; ring
    have hcs : |dotProduct vRight w| ≤ Matrix.qNorm 1 vRight * Matrix.qNorm 1 w := by
      simpa only [Matrix.qInner_one] using
        Matrix.abs_qInner_le_qNorm_mul_qNorm
          (Matrix.PosDef.one (n := Fin k ⊕ Fin 1) (R := ℝ)).posSemidef vRight w
    rw [hact, Matrix.qNorm_smul]
    calc |dotProduct vRight w| * Matrix.qNorm 1 vLeft
        ≤ (Matrix.qNorm 1 vRight * Matrix.qNorm 1 w) * Matrix.qNorm 1 vLeft :=
          mul_le_mul_of_nonneg_right hcs (Matrix.qNorm_nonneg 1 _)
      _ = Matrix.qNorm 1 vLeft * Matrix.qNorm 1 vRight * Matrix.qNorm 1 w := by ring
  calc ‖Nblk.submatrix finSumFinEquiv.symm finSumFinEquiv.symm‖
      ≤ ‖Nblk‖ := hperm
    _ ≤ ‖Ablk‖ + ‖s⁻¹ • Matrix.vecMulVec vLeft vRight‖ := norm_add_le _ _
    _ ≤ ‖A‖ + |s|⁻¹ * (Matrix.qNorm 1 vLeft * Matrix.qNorm 1 vRight) := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv]
        exact add_le_add hblk (mul_le_mul_of_nonneg_left hr1 (inv_nonneg.mpr (abs_nonneg s)))
    _ = ‖A‖ + |s|⁻¹ * Matrix.qNorm 1 vLeft * Matrix.qNorm 1 vRight := by ring

private lemma deim_greedy_step_inv_eq {N m k : ℕ} [NeZero N] (hk1 : k + 1 ≤ m)
    {U : Matrix (Fin N) (Fin m) ℝ} (hU : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) U)
    {s : ℝ} (hs : s = Matrix.deimResidual (Matrix.deimPrefixMatrix U k (Nat.le_of_succ_le hk1))
      (Matrix.deimIndicesPrefix U k (Nat.le_of_succ_le hk1)) (fun i ↦ U i ⟨k, hk1⟩)
      (Matrix.deimArgmax (Matrix.deimResidual (Matrix.deimPrefixMatrix U k (Nat.le_of_succ_le hk1))
        (Matrix.deimIndicesPrefix U k (Nat.le_of_succ_le hk1)) (fun i ↦ U i ⟨k, hk1⟩))))
    (hs_ne : s ≠ 0) :
    let hk : k ≤ m := Nat.le_of_succ_le hk1
    let Uk := Matrix.deimPrefixMatrix U k hk
    let pk := Matrix.deimIndicesPrefix U k hk
    let Mk := (Matrix.deimSelectionMatrix pk)ᵀ * Uk
    let u : Fin N → ℝ := fun i ↦ U i ⟨k, hk1⟩
    let pLast := Matrix.deimArgmax (Matrix.deimResidual Uk pk u)
    let vLeft : Fin k ⊕ Fin 1 → ℝ :=
      Sum.elim (-(Mk⁻¹ *ᵥ ((Matrix.deimSelectionMatrix pk)ᵀ *ᵥ u))) (fun _ ↦ 1)
    let vRight : Fin k ⊕ Fin 1 → ℝ :=
      Sum.elim (-((Mk⁻¹)ᵀ *ᵥ fun j ↦ Uk pLast j)) (fun _ ↦ 1)
    ((Matrix.deimSelectionMatrix (Matrix.deimIndicesPrefix U (k + 1) hk1))ᵀ *
        Matrix.deimPrefixMatrix U (k + 1) hk1)⁻¹ =
      (Matrix.fromBlocks Mk⁻¹ 0 0 0 + s⁻¹ • Matrix.vecMulVec vLeft vRight).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  dsimp only
  have hk : k ≤ m := Nat.le_of_succ_le hk1
  have hInv_k := (Matrix.deimIndicesPrefix_injective_and_isUnit
    (Matrix.mulVec_injective_iff.mp hU.mulVec_injective) k hk).2
  set Uk := Matrix.deimPrefixMatrix U k hk
  set pk := Matrix.deimIndicesPrefix U k hk
  set Zk := Matrix.deimSelectionMatrix pk
  set Mk := Zkᵀ * Uk
  set Mk1 := (Matrix.deimSelectionMatrix (Matrix.deimIndicesPrefix U (k + 1) hk1))ᵀ *
    Matrix.deimPrefixMatrix U (k + 1) hk1
  let u : Fin N → ℝ := fun i ↦ U i ⟨k, hk1⟩
  let r := Matrix.deimResidual Uk pk u
  let pLast := Matrix.deimArgmax r
  let B : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun i _ ↦ (Zkᵀ *ᵥ u) i
  let C : Matrix (Fin 1) (Fin k) ℝ := Matrix.of fun _ j ↦ Uk pLast j
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ u pLast
  have hcast : ∀ i : Fin k, Fin.castAdd 1 i = i.castSucc := fun _ ↦ Fin.ext rfl
  have hlast : ∀ h : 0 < 1, Fin.natAdd k (⟨0, h⟩ : Fin 1) = Fin.last k :=
    fun _ ↦ Fin.ext (Nat.add_zero k)
  have hsub : Mk1.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks Mk B C D := by
    ext (i | i) (j | j)
    · simp only [Mk1, Mk, Uk, Zk, pk, Matrix.transpose_deimSelectionMatrix_mul,
        Matrix.submatrix_apply, id_eq, Matrix.deimPrefixMatrix_apply, Matrix.fromBlocks_apply₁₁,
        finSumFinEquiv_apply_left, hcast, Matrix.deimIndicesPrefix_succ, Matrix.deimGreedyStep_def,
        Fin.snoc_castSucc, Fin.castLE_castSucc]
    · fin_cases j
      simp only [Mk1, B, Zk, u, Matrix.transpose_deimSelectionMatrix_mul,
        Matrix.transpose_deimSelectionMatrix_mulVec, Function.comp_apply, Matrix.submatrix_apply,
        id_eq, Matrix.deimPrefixMatrix_apply, Matrix.fromBlocks_apply₁₂, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, hcast, Matrix.deimIndicesPrefix_succ, Matrix.deimGreedyStep_def,
        Fin.snoc_castSucc, Matrix.of_apply]; rfl
    · fin_cases i
      simp only [Mk1, C, Uk, pLast, r, Matrix.transpose_deimSelectionMatrix_mul,
        Matrix.submatrix_apply, id_eq, Matrix.deimPrefixMatrix_apply, Matrix.fromBlocks_apply₂₁,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hcast, hlast,
        Matrix.deimIndicesPrefix_succ, Matrix.deimGreedyStep_def, Fin.snoc_last,
        Fin.castLE_castSucc, Matrix.of_apply]; rfl
    · fin_cases i; fin_cases j
      simp only [Mk1, D, u, pLast, r, Matrix.transpose_deimSelectionMatrix_mul,
        Matrix.submatrix_apply, id_eq, Matrix.deimPrefixMatrix_apply, Matrix.fromBlocks_apply₂₂,
        finSumFinEquiv_apply_right, hlast, Matrix.deimIndicesPrefix_succ, Matrix.deimGreedyStep_def,
        Fin.snoc_last, Matrix.of_apply]; rfl
  have hschur : D - C * Mk⁻¹ * B = Matrix.of fun _ _ ↦ s := by
    have hr_def : r = u - Uk *ᵥ (Mk⁻¹ *ᵥ (Zkᵀ *ᵥ u)) := Matrix.deimResidual_def Uk pk u
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [Matrix.sub_apply, Matrix.of_apply, D, hs]
    change u pLast - (C * Mk⁻¹ * B) 0 0 = r pLast
    rw [hr_def, Pi.sub_apply]
    congr 1
    change ((C * Mk⁻¹) *ᵥ (Zkᵀ *ᵥ u)) 0 = (Uk *ᵥ (Mk⁻¹ *ᵥ (Zkᵀ *ᵥ u))) pLast
    rw [← Matrix.mulVec_mulVec]; rfl
  let vLeft : Fin k ⊕ Fin 1 → ℝ := Sum.elim (-(Mk⁻¹ *ᵥ (Zkᵀ *ᵥ u))) (fun _ ↦ 1)
  let vRight : Fin k ⊕ Fin 1 → ℝ := Sum.elim (-((Mk⁻¹)ᵀ *ᵥ fun j ↦ Uk pLast j)) (fun _ ↦ 1)
  let invBlk : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks Mk⁻¹ 0 0 0 + s⁻¹ • Matrix.vecMulVec vLeft vRight
  have hblk_mul : Matrix.fromBlocks Mk B C D * invBlk = 1 :=
    fromBlocks_mul_schurInv_eq_one hInv_k B C D hs_ne hschur
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  have hmul : (Mk1 * invBlk.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) i j =
      (Matrix.fromBlocks Mk B C D * invBlk)
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by
    rw [← hsub, Matrix.mul_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp finSumFinEquiv _).symm.trans (Finset.sum_congr rfl fun x _ ↦ by simp)
  rw [hmul, hblk_mul]; simp only [Matrix.one_apply, Equiv.apply_eq_iff_eq]

private lemma deim_greedy_step_inv_norm_le {N m k : ℕ} [NeZero N] (hk0 : 1 ≤ k) (hk1 : k + 1 ≤ m)
    {U : Matrix (Fin N) (Fin m) ℝ} (hU : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) U) :
    ‖((Matrix.deimSelectionMatrix (Matrix.deimIndicesPrefix U (k + 1) hk1))ᵀ *
      Matrix.deimPrefixMatrix U (k + 1) hk1)⁻¹‖ ≤
      (1 + Real.sqrt (2 * (N : ℝ))) *
        ‖((Matrix.deimSelectionMatrix (Matrix.deimIndicesPrefix U k (Nat.le_of_succ_le hk1)))ᵀ *
          Matrix.deimPrefixMatrix U k (Nat.le_of_succ_le hk1))⁻¹‖ := by
  have hk : k ≤ m := Nat.le_of_succ_le hk1
  set Uk := Matrix.deimPrefixMatrix U k hk
  set pk := Matrix.deimIndicesPrefix U k hk
  set Zk := Matrix.deimSelectionMatrix pk
  set Mk := Zkᵀ * Uk
  have hUk := isQOrthonormal_deimPrefixMatrix hk hU
  let u : Fin N → ℝ := fun i ↦ U i ⟨k, hk1⟩
  let c : Fin k → ℝ := Mk⁻¹ *ᵥ (Zkᵀ *ᵥ u)
  let r : Fin N → ℝ := Matrix.deimResidual Uk pk u
  let pLast : Fin N := Matrix.deimArgmax r
  let s : ℝ := r pLast
  let row : Fin k → ℝ := fun j ↦ Uk pLast j
  have hr_def : r = u - Uk *ᵥ c := Matrix.deimResidual_def Uk pk u
  have hUtU : Uᵀ * U = 1 := by
    simpa only [Matrix.mul_one] using (Matrix.isQOrthonormal_def 1 U).mp hU
  have hortho : Ukᵀ *ᵥ u = 0 := by
    ext j
    have hne : (Fin.castLE hk j : Fin m) ≠ ⟨k, hk1⟩ := fun heq ↦
      Nat.ne_of_lt j.2 (congrArg Fin.val heq)
    simpa only [Uk, u, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.deimPrefixMatrix_apply, Matrix.one_apply_ne hne, Pi.zero_apply] using
      congrFun (congrFun hUtU (Fin.castLE hk j)) ⟨k, hk1⟩
  have hu1 : dotProduct u u = 1 := by
    simpa only [u, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] using
      congrFun (congrFun hUtU ⟨k, hk1⟩) ⟨k, hk1⟩
  have hs_ne : s ≠ 0 := Matrix.deimArgmax_apply_ne_zero fun h0 ↦ by
    have hu_eq : u = Uk *ᵥ c := sub_eq_zero.mp (hr_def.symm.trans h0)
    have hdot : dotProduct u u = 0 := by
      calc dotProduct u u = dotProduct u (Uk *ᵥ c) := congrArg (dotProduct u) hu_eq
        _ = dotProduct (Ukᵀ *ᵥ u) c := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = 0 := by rw [hortho, zero_dotProduct]
    linarith
  let vLeft : Fin k ⊕ Fin 1 → ℝ := Sum.elim (-c) (fun _ ↦ 1)
  let vRight : Fin k ⊕ Fin 1 → ℝ := Sum.elim (-((Mk⁻¹)ᵀ *ᵥ row)) (fun _ ↦ 1)
  have hMk1_inv := deim_greedy_step_inv_eq hk1 hU rfl hs_ne
  have hvLeft_le : Matrix.qNorm 1 vLeft ≤ Real.sqrt (N : ℝ) * |s| := by
    have hPyth : Matrix.qNormSq 1 vLeft = Matrix.qNormSq 1 r := by
      have hcross : Matrix.qInner (1 : Matrix (Fin N) (Fin N) ℝ) u (Uk *ᵥ c) = 0 := by
        rw [Matrix.qInner_one, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hortho,
          zero_dotProduct]
      have hr_sq : Matrix.qNormSq 1 r = 1 + dotProduct c c := by
        rw [hr_def, Matrix.qNormSq_sub Matrix.isSymm_one, hcross, Matrix.qNormSq_one, hu1,
          hUk.qNormSq_mulVec]; ring
      rw [hr_sq, Matrix.qNormSq_one, dotProduct, Fintype.sum_sum_type]
      simp only [vLeft, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul_neg,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one]
      rw [add_comm]; rfl
    have hr_le : Matrix.qNormSq 1 r ≤ (N : ℝ) * |s| ^ 2 := by
      rw [Matrix.qNormSq_one, dotProduct]
      calc ∑ i : Fin N, r i * r i
          ≤ ∑ _i : Fin N, |s| ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (Matrix.le_abs_deimArgmax r i) 2
        _ = (N : ℝ) * |s| ^ 2 := by simp
    rw [Matrix.qNorm_def, hPyth]
    exact (Real.sqrt_le_sqrt hr_le).trans_eq
      (by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (abs_nonneg s)])
  have hvRight_le : Matrix.qNorm 1 vRight ≤ Real.sqrt 2 * ‖Mk⁻¹‖ := by
    have hrow_le : Matrix.qNorm 1 row ≤ 1 := by
      rw [show row = Ukᵀ *ᵥ Pi.single pLast (1 : ℝ) by ext j; rw [Matrix.mulVec_single]; simp [row]]
      exact (qNorm_one_transpose_mulVec_le hUk _).trans_eq (qNorm_one_single pLast)
    have h1_le := one_le_l2_opNorm_inv_deimPrefix hk0 hk hU
    have hMkT_le : Matrix.qNorm 1 ((Mk⁻¹)ᵀ *ᵥ row) ≤ ‖Mk⁻¹‖ :=
      (qNorm_one_mulVec_le_l2OpNorm (Mk⁻¹)ᵀ row).trans
        (by rw [Matrix.l2_opNorm_transpose]; exact mul_le_of_le_one_right (norm_nonneg _) hrow_le)
    have hvR_sq : Matrix.qNormSq 1 vRight ≤ 2 * ‖Mk⁻¹‖ ^ 2 := by
      have hsum : Matrix.qNormSq 1 vRight = Matrix.qNormSq 1 ((Mk⁻¹)ᵀ *ᵥ row) + 1 := by
        rw [Matrix.qNormSq_one, Matrix.qNormSq_one, dotProduct, Fintype.sum_sum_type]
        simp only [vRight, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul_neg,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one]; rfl
      have hsq1 : Matrix.qNormSq 1 ((Mk⁻¹)ᵀ *ᵥ row) ≤ ‖Mk⁻¹‖ ^ 2 := by
        rw [← Matrix.qNorm_sq (Matrix.PosDef.one (n := Fin k) (R := ℝ)).posSemidef]
        exact pow_le_pow_left₀ (Matrix.qNorm_nonneg 1 _) hMkT_le 2
      rw [hsum]; nlinarith
    rw [Matrix.qNorm_def]
    exact (Real.sqrt_le_sqrt hvR_sq).trans_eq
      (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)])
  have hs_pos : 0 < |s| := abs_pos.mpr hs_ne
  have h1 : |s|⁻¹ * Matrix.qNorm 1 vLeft ≤ Real.sqrt (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hvLeft_le (inv_nonneg.mpr hs_pos.le)
    rwa [show |s|⁻¹ * (Real.sqrt (N : ℝ) * |s|) = Real.sqrt (N : ℝ) by field_simp [hs_pos.ne']] at h
  have hprod : |s|⁻¹ * Matrix.qNorm 1 vLeft * Matrix.qNorm 1 vRight ≤
      Real.sqrt (2 * (N : ℝ)) * ‖Mk⁻¹‖ :=
    (mul_le_mul h1 hvRight_le (Matrix.qNorm_nonneg 1 _) (Real.sqrt_nonneg _)).trans_eq
      (by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring)
  calc ‖((Matrix.deimSelectionMatrix (Matrix.deimIndicesPrefix U (k + 1) hk1))ᵀ *
          Matrix.deimPrefixMatrix U (k + 1) hk1)⁻¹‖
      ≤ ‖Mk⁻¹‖ + |s|⁻¹ * Matrix.qNorm 1 vLeft * Matrix.qNorm 1 vRight := by
        rw [hMk1_inv]; exact l2_opNorm_submatrix_schurInv_le Mk⁻¹ s vLeft vRight
    _ ≤ ‖Mk⁻¹‖ + Real.sqrt (2 * (N : ℝ)) * ‖Mk⁻¹‖ := add_le_add le_rfl hprod
    _ = (1 + Real.sqrt (2 * (N : ℝ))) * ‖Mk⁻¹‖ := by ring

/-- **Chaturantabut–Sorensen greedy DEIM crude bound**: for any Euclidean-orthonormal basis
`U : Matrix (Fin N) (Fin m) ℝ` (`1 ≤ m`, `NeZero N`) and greedy selection matrix
`Z = Matrix.deimSelectionMatrix (Matrix.deimIndices U)`,
`‖(Zᵀ U)⁻¹‖_2 ≤ (1 + √(2 N))^(m - 1) ‖u_1‖_∞⁻¹`. -/
theorem deim_greedy_inv_norm_le {N m : ℕ} [NeZero N] (hm : 1 ≤ m)
    {U : Matrix (Fin N) (Fin m) ℝ}
    (hU : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) U) :
    let Z : Matrix (Fin N) (Fin m) ℝ := Matrix.deimSelectionMatrix (Matrix.deimIndices U)
    ‖(Zᵀ * U)⁻¹‖ ≤
      (1 + Real.sqrt (2 * (N : ℝ))) ^ (m - 1) *
        (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ |U i ⟨0, hm⟩|))⁻¹ := by
  dsimp only
  have hind : ∀ (j : ℕ) (hj : j + 1 ≤ m),
      ‖((Matrix.deimSelectionMatrix (Matrix.deimIndicesPrefix U (j + 1) hj))ᵀ *
        Matrix.deimPrefixMatrix U (j + 1) hj)⁻¹‖ ≤
        (1 + Real.sqrt (2 * (N : ℝ))) ^ j *
          (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ |U i ⟨0, hm⟩|))⁻¹ := by
    intro j; induction j with
    | zero => intro _; rw [pow_zero, one_mul]; exact (deim_greedy_base_inv_norm_eq hm hU).le
    | succ j ih =>
      intro hj1
      have hstep := deim_greedy_step_inv_norm_le (Nat.succ_pos j) hj1 hU
      exact (hstep.trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj1))
        (by positivity))).trans_eq (by rw [pow_succ']; ring)
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  simpa only [Nat.add_sub_cancel, Matrix.deimIndices_def, Matrix.deimPrefixMatrix_self] using
    hind j le_rfl

/-- Combined greedy DEIM projection error bound using the Chaturantabut–Sorensen crude constant. -/
theorem deim_error_bound_greedy_crude {N m : ℕ} [NeZero N] (hm : 1 ≤ m)
    {U : Matrix (Fin N) (Fin m) ℝ}
    (hU : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) U) (f : Fin N → ℝ) :
    let Z : Matrix (Fin N) (Fin m) ℝ := Matrix.deimSelectionMatrix (Matrix.deimIndices U)
    Matrix.qNorm 1 (f - deimObliqProj U Z *ᵥ f) ≤
      (1 + Real.sqrt (2 * (N : ℝ))) ^ (m - 1) *
        (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ |U i ⟨0, hm⟩|))⁻¹ *
        Matrix.qNorm 1 ((1 - U * Uᵀ) *ᵥ f) :=
  (deim_error_bound_greedy hm hU f).trans
    (mul_le_mul_of_nonneg_right (deim_greedy_inv_norm_le hm hU) (Matrix.qNorm_nonneg 1 _))

end GreedyCrudeBound

/-! ### 6. Drmač–Gugercin / Gu–Eisenstat sRRQR Tighter Bound -/

section SrrqrBound

/-- **Drmač–Gugercin / Gu–Eisenstat sRRQR tighter bound**: given a Euclidean-orthonormal basis
`U : Matrix (Fin N) (Fin m) ℝ`, complementary selection matrices `Z : Matrix (Fin N) (Fin m) ℝ`
and `Zperp : Matrix (Fin N) (Fin k) ℝ` with `Z * Zᵀ + Zperp * Zperpᵀ = 1` and invertible `Zᵀ * U`,
if every entry of `W = Zperpᵀ * U * (Zᵀ * U)⁻¹` satisfies `|W i j| ≤ η`, then
`‖(Zᵀ U)⁻¹‖_2 ≤ √(1 + η^2 m k)`. -/
theorem deim_srrqr_inv_norm_le {N m k : ℕ} {U Z : Matrix (Fin N) (Fin m) ℝ}
    {Zperp : Matrix (Fin N) (Fin k) ℝ} {η : ℝ}
    (hU : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) U)
    (hcomp : Z * Zᵀ + Zperp * Zperpᵀ = 1)
    (hInv : IsUnit (Zᵀ * U))
    (hη : ∀ (i : Fin k) (j : Fin m), |(Zperpᵀ * U * (Zᵀ * U)⁻¹) i j| ≤ η) :
    ‖(Zᵀ * U)⁻¹‖ ≤ Real.sqrt (1 + η ^ 2 * (m : ℝ) * (k : ℝ)) := by
  set A := Zᵀ * U; set B := Zperpᵀ * U; set W := B * A⁻¹
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hInv
  have hinv_gram : (A⁻¹)ᵀ * A⁻¹ = 1 + Wᵀ * W := by
    have hL : (A⁻¹)ᵀ * Aᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv A hAdet, Matrix.transpose_one]
    calc (A⁻¹)ᵀ * A⁻¹ = (A⁻¹)ᵀ * (Aᵀ * A + Bᵀ * B) * A⁻¹ := by
          rw [Matrix.complementary_selection_gram_add hU hcomp, Matrix.mul_one]
      _ = (A⁻¹)ᵀ * Aᵀ * A * A⁻¹ + ((A⁻¹)ᵀ * Bᵀ) * (B * A⁻¹) := by
          rw [Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = 1 + Wᵀ * W := by
          rw [hL, Matrix.one_mul, Matrix.mul_nonsing_inv A hAdet, ← Matrix.transpose_mul]
  rw [← qOpNorm_one_eq_l2_opNorm]
  refine Matrix.qOpNorm_le_of_forall_le (Real.sqrt_nonneg _) fun y ↦ ?_
  have hq_sq : Matrix.qNormSq 1 (A⁻¹ *ᵥ y) = Matrix.qNormSq 1 y + Matrix.qNormSq 1 (W *ᵥ y) := by
    have hquad : ∀ {p : ℕ} (M : Matrix (Fin p) (Fin m) ℝ),
        Matrix.qNormSq 1 (M *ᵥ y) = dotProduct y ((Mᵀ * M) *ᵥ y) := fun M ↦ by
      rw [Matrix.qNormSq_one, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, dotProduct_comm]
    rw [hquad A⁻¹, hinv_gram, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
      ← Matrix.qNormSq_one, ← hquad W]
  have hWy_sq : Matrix.qNormSq 1 (W *ᵥ y) ≤ η ^ 2 * (m : ℝ) * (k : ℝ) * Matrix.qNormSq 1 y := by
    rw [Matrix.qNormSq_one, dotProduct]
    have hrow : ∀ i : Fin k, (W *ᵥ y) i * (W *ᵥ y) i ≤
        η ^ 2 * (m : ℝ) * Matrix.qNormSq 1 y := fun i ↦ by
      rw [← sq]
      have hWsum : ∑ j : Fin m, W i j ^ 2 ≤ η ^ 2 * (m : ℝ) := by
        calc ∑ j : Fin m, W i j ^ 2
            ≤ ∑ _j : Fin m, η ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hη i j) 2
          _ = η ^ 2 * (m : ℝ) := by simp [mul_comm]
      have hy_sq : ∑ j : Fin m, y j ^ 2 = Matrix.qNormSq 1 y := by
        rw [Matrix.qNormSq_one, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ sq (y j)
      simpa only [Matrix.mulVec, dotProduct, hy_sq] using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ W i j) y).trans
          (mul_le_mul_of_nonneg_right hWsum (Finset.sum_nonneg fun j _ ↦ sq_nonneg (y j)))
    exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (by simp; ring)
  rw [Matrix.qNorm_def, Matrix.qNorm_def, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by rw [hq_sq]; linarith)

/-- Exact dimension specialization of the Drmač–Gugercin / Gu–Eisenstat sRRQR bound for a
complementary selection partition of `Fin N` into `m` selected and `N - m` remaining indices:
`‖(Zᵀ U)⁻¹‖_2 ≤ √(1 + η^2 m (N - m))`. -/
theorem deim_srrqr_inv_norm_le_sub {N m : ℕ} {U Z : Matrix (Fin N) (Fin m) ℝ}
    {Zperp : Matrix (Fin N) (Fin (N - m)) ℝ} {η : ℝ}
    (hU : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) U)
    (hcomp : Z * Zᵀ + Zperp * Zperpᵀ = 1)
    (hInv : IsUnit (Zᵀ * U))
    (hη : ∀ (i : Fin (N - m)) (j : Fin m), |(Zperpᵀ * U * (Zᵀ * U)⁻¹) i j| ≤ η) :
    ‖(Zᵀ * U)⁻¹‖ ≤ Real.sqrt (1 + η ^ 2 * (m : ℝ) * ((N : ℝ) - (m : ℝ))) := by
  have hmN : m ≤ N := by
    simpa only [Fintype.card_fin] using Matrix.card_le_of_isUnit_transpose_mul hInv
  simpa only [Nat.cast_sub hmN] using deim_srrqr_inv_norm_le hU hcomp hInv hη

/-- Combined sRRQR DEIM projection error bound using the Drmač–Gugercin / Gu–Eisenstat constant. -/
theorem deim_error_bound_srrqr {N m k : ℕ} (hm : 1 ≤ m) {U Z : Matrix (Fin N) (Fin m) ℝ}
    {Zperp : Matrix (Fin N) (Fin k) ℝ} {η : ℝ}
    (hU : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) U)
    (hZ : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) Z)
    (hcomp : Z * Zᵀ + Zperp * Zperpᵀ = 1)
    (hInv : IsUnit (Zᵀ * U))
    (hη : ∀ (i : Fin k) (j : Fin m), |(Zperpᵀ * U * (Zᵀ * U)⁻¹) i j| ≤ η) (f : Fin N → ℝ) :
    Matrix.qNorm 1 (f - deimObliqProj U Z *ᵥ f) ≤
      Real.sqrt (1 + η ^ 2 * (m : ℝ) * (k : ℝ)) * Matrix.qNorm 1 ((1 - U * Uᵀ) *ᵥ f) :=
  (deim_error_bound hm hU hZ hInv f).trans
    (mul_le_mul_of_nonneg_right (deim_srrqr_inv_norm_le hU hcomp hInv hη) (Matrix.qNorm_nonneg 1 _))

end SrrqrBound

/-! ### 7. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Concrete POD optimality, invariance, and energy-criterion witness on `Fin 2`**: for
`E = diag(3, 1)` (singular values `3 > 1 > 0`), the rank-1 POD error equals `1`, strictly beating
`Φ_bad = [0, 1]ᵀ` (error `9`); post-multiplication by a `2 × 2` rotation preserves the objective;
and `podEnergyRatio E 1 = 3 / 4`, `podEnergyRatio E 2 = 1`. -/
theorem pod_optimality_and_energy_witness_fin_two :
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
    let Φbad : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then (3 / 5 : ℝ) else -4 / 5)
        else (if j = 0 then (4 / 5 : ℝ) else 3 / 5)
    Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Φbad ∧
      Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      frobeniusNormSq (E - podBasis (by decide : 1 ≤ min 2 2) E *
        (podBasis (by decide : 1 ≤ min 2 2) E)ᵀ * E) = 1 ∧
      frobeniusNormSq (E - Φbad * Φbadᵀ * E) = 9 ∧
      frobeniusNormSq (E - (1 * Q) * (1 * Q)ᵀ * E) =
        frobeniusNormSq (E - (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1ᵀ * E) ∧
      podEnergyRatio E 1 = 3 / 4 ∧
      podEnergyRatio E 2 = 1 := by
  dsimp only
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
  let Φbad : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (3 / 5 : ℝ) else -4 / 5)
      else (if j = 0 then (4 / 5 : ℝ) else 3 / 5)
  let I₂ : Matrix (Fin 2) (Fin (min 2 2)) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let D : Matrix.CompactSVD 2 2 (min 2 2) := ⟨I₂, ![3, 1], I₂⟩
  have hD : D.IsOrderedThinSVD E := by
    refine ⟨⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one, ?_, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> norm_num [D]
    · rw [Matrix.CompactSVD.eval_def]
      change Matrix.diagonal (![3, 1] : Fin 2 → ℝ) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal (![3, 1] : Fin 2 → ℝ) *
          (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
      simp
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [D] at hij ⊢
  have hΦbad : Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Φbad := by
    rw [Matrix.isQOrthonormal_def]; ext i j; fin_cases i; fin_cases j; simp [Φbad, Matrix.mul_apply]
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hpod_err : frobeniusNormSq (E - podBasis (by decide : 1 ≤ min 2 2) E *
      (podBasis (by decide : 1 ≤ min 2 2) E)ᵀ * E) = 1 := by
    rw [podBasis_projError_eq_tail_sum_sq (by decide : 1 ≤ min 2 2) E,
      (Matrix.isOrderedThinSVD_canonicalThinSVD E).singularValues_unique hD]
    change (∑ x : Fin 2, if 1 ≤ x.1 then (![3, 1] : Fin 2 → ℝ) x ^ 2 else 0) = 1
    rw [Fin.sum_univ_two]; norm_num
  have hbad_err : frobeniusNormSq (E - Φbad * Φbadᵀ * E) = 9 := by
    rw [frobeniusNormSq_def]; simp [E, Φbad, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have her1 : podEnergyRatio E 1 = 3 / 4 := by
    rw [podEnergyRatio_eq_of_isOrderedThinSVD hD 1]
    change (∑ x : Fin 2, if x.1 < 1 then (![3, 1] : Fin 2 → ℝ) x else 0) /
      (∑ x : Fin 2, (![3, 1] : Fin 2 → ℝ) x) = 3 / 4
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  have her2 : podEnergyRatio E 2 = 1 := by
    rw [podEnergyRatio_eq_of_isOrderedThinSVD hD 2]
    change (∑ x : Fin 2, if x.1 < 2 then (![3, 1] : Fin 2 → ℝ) x else 0) /
      (∑ x : Fin 2, (![3, 1] : Fin 2 → ℝ) x) = 1
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  exact ⟨hΦbad, hQ, hpod_err, hbad_err, frobeniusNormSq_proj_mul_orthogonal E 1 hQ, her1, her2⟩

/-- **Concrete greedy DEIM and sRRQR witness on `Fin 3 × Fin 2`**: for the orthonormal `3 × 2`
basis `U` with columns `(3/5, 4/5, 0)` and `(0, 0, 1)`, greedy DEIM selects `![1, 2]`,
`Zᵀ * U = diag(4/5, 1)` is invertible with `‖(Zᵀ * U)⁻¹‖ = 5 / 4`, the DEIM error bound is
attained with equality at `f = ![1, 0, 0]`, and the complementary sRRQR partition (`Zperp` at
index `0`) satisfies `η = 3 / 4` yielding a strictly sharper bound than the greedy crude bound. -/
theorem deim_greedy_and_srrqr_witness_fin_three :
    let U : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if j = 0 then (if i = 0 then (3 / 5 : ℝ) else if i = 1 then 4 / 5 else 0)
        else (if i = 2 then 1 else 0)
    let p : Fin 2 → Fin 3 := Matrix.deimIndices U
    let Z : Matrix (Fin 3) (Fin 2) ℝ := Matrix.deimSelectionMatrix p
    let Zperp : Matrix (Fin 3) (Fin 1) ℝ := Matrix.deimSelectionMatrix (fun _ : Fin 1 ↦ (0 : Fin 3))
    let f : Fin 3 → ℝ := ![1, 0, 0]
    Matrix.IsQOrthonormal (1 : Matrix (Fin 3) (Fin 3) ℝ) U ∧
      p = ![1, 2] ∧
      IsUnit (Zᵀ * U) ∧
      Z * Zᵀ + Zperp * Zperpᵀ = 1 ∧
      ‖(Zᵀ * U)⁻¹‖ = 5 / 4 ∧
      (∀ (i : Fin 1) (j : Fin 2), |(Zperpᵀ * U * (Zᵀ * U)⁻¹) i j| ≤ 3 / 4) ∧
      Matrix.qNorm 1 (f - deimObliqProj U Z *ᵥ f) =
        ‖(Zᵀ * U)⁻¹‖ * Matrix.qNorm 1 ((1 - U * Uᵀ) *ᵥ f) ∧
      Real.sqrt (1 + (3 / 4 : ℝ) ^ 2 * 2 * (3 - 2)) <
        (1 + Real.sqrt (2 * 3)) ^ (2 - 1) *
          (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 3 ↦ |U i ⟨0, by decide⟩|))⁻¹ := by
  dsimp only
  let U : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if j = 0 then (if i = 0 then (3 / 5 : ℝ) else if i = 1 then 4 / 5 else 0)
      else (if i = 2 then 1 else 0)
  let p : Fin 2 → Fin 3 := Matrix.deimIndices U
  let Z : Matrix (Fin 3) (Fin 2) ℝ := Matrix.deimSelectionMatrix p
  let Zperp : Matrix (Fin 3) (Fin 1) ℝ := Matrix.deimSelectionMatrix (fun _ : Fin 1 ↦ (0 : Fin 3))
  let f : Fin 3 → ℝ := ![1, 0, 0]
  have hU : Matrix.IsQOrthonormal (1 : Matrix (Fin 3) (Fin 3) ℝ) U := by
    rw [Matrix.isQOrthonormal_def]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]; norm_num
  have hp0_pref : Matrix.deimIndicesPrefix U 1 (by decide) 0 = 1 := by
    let r0 := Matrix.deimResidual (Matrix.deimPrefixMatrix U 0 (Nat.zero_le 2))
      (Matrix.deimIndicesPrefix U 0 (Nat.zero_le 2)) (fun i ↦ U i ⟨0, by decide⟩)
    have hmax := Matrix.le_abs_deimArgmax r0 1
    have hpeq : Matrix.deimIndicesPrefix U 1 (by decide) 0 = Matrix.deimArgmax r0 := by
      change Matrix.deimIndicesPrefix U 1 (by decide) (Fin.last 0) = Matrix.deimArgmax r0
      rw [Matrix.deimIndicesPrefix_succ, Matrix.deimGreedyStep_def, Fin.snoc_last]
    have hres : ∀ i : Fin 3, r0 i = U i 0 := fun i ↦ by simp [r0, Matrix.deimResidual_def]
    rw [← hpeq, hres 1, hres _] at hmax
    match h : Matrix.deimIndicesPrefix U 1 (by decide) 0 with
    | 0 => rw [h] at hmax; simp [U] at hmax; norm_num at hmax
    | 1 => rfl
    | 2 => rw [h] at hmax; simp [U] at hmax
  have hp0 : p 0 = 1 := by
    change Matrix.deimIndices U (Fin.castSucc 0) = 1
    rw [Matrix.deimIndices_def, Matrix.deimIndicesPrefix_succ, Matrix.deimGreedyStep_def,
      Fin.snoc_castSucc, hp0_pref]
  have hp1 : p 1 = 2 := by
    let U1 := Matrix.deimPrefixMatrix U 1 (by decide)
    let p1 := Matrix.deimIndicesPrefix U 1 (by decide)
    let r1 := Matrix.deimResidual U1 p1 (fun i ↦ U i ⟨1, by decide⟩)
    have hmax := Matrix.le_abs_deimArgmax r1 2
    have hpeq : p 1 = Matrix.deimArgmax r1 := by
      change Matrix.deimIndices U (Fin.last 1) = Matrix.deimArgmax r1
      rw [Matrix.deimIndices_def, Matrix.deimIndicesPrefix_succ, Matrix.deimGreedyStep_def,
        Fin.snoc_last]
    have hres : ∀ i : Fin 3, r1 i = if i = 2 then 1 else 0 := fun i ↦ by
      have hsel : (Matrix.deimSelectionMatrix p1)ᵀ *ᵥ (fun k ↦ U k ⟨1, by decide⟩) = 0 := by
        ext a; fin_cases a; simp [Matrix.transpose_deimSelectionMatrix_mulVec, p1, hp0_pref, U]
      rw [show r1 = (fun k ↦ U k ⟨1, by decide⟩) -
          U1 *ᵥ (((Matrix.deimSelectionMatrix p1)ᵀ * U1)⁻¹ *ᵥ
            ((Matrix.deimSelectionMatrix p1)ᵀ *ᵥ (fun k ↦ U k ⟨1, by decide⟩))) from
        Matrix.deimResidual_def U1 p1 _, hsel, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
      simp [U]
    rw [← hpeq, hres 2, hres (p 1)] at hmax
    match h : p 1 with
    | 0 => rw [h] at hmax; norm_num at hmax
    | 1 => rw [h] at hmax; norm_num at hmax
    | 2 => rfl
  have hp_eq : p = ![1, 2] := by
    ext j; fin_cases j <;> [simpa using congrArg Fin.val hp0; simpa using congrArg Fin.val hp1]
  have hInv := Matrix.isUnit_transpose_deimSelectionMatrix_mul_of_isQOrthonormal hU
  have hcomp : Z * Zᵀ + Zperp * Zperpᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Z, Zperp, hp_eq, Matrix.mul_apply, Matrix.deimSelectionMatrix_apply, Fin.sum_univ_two]
  have hZU : Zᵀ * U = Matrix.diagonal ![4 / 5, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Z, U, hp_eq, Matrix.transpose_deimSelectionMatrix_mul]
  have hZU_inv : (Zᵀ * U)⁻¹ = Matrix.diagonal ![5 / 4, 1] :=
    Matrix.inv_eq_right_inv (by
      rw [hZU]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hnorm : ‖(Zᵀ * U)⁻¹‖ = 5 / 4 := by
    rw [hZU_inv, Matrix.l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> norm_num) (by simpa using norm_le_pi_norm (![5 / 4, 1] : Fin 2 → ℝ) 0)
  have hW : ∀ (i : Fin 1) (j : Fin 2), |(Zperpᵀ * U * (Zᵀ * U)⁻¹) i j| ≤ 3 / 4 := fun i j ↦ by
    fin_cases i; fin_cases j <;>
      simp [Zperp, U, hZU_inv, Matrix.transpose_deimSelectionMatrix_mul, Matrix.mul_apply] <;>
      norm_num
  have hPf : deimObliqProj U Z *ᵥ f = 0 := by
    have hZf : Zᵀ *ᵥ f = 0 := by
      ext j; fin_cases j <;>
        simp [Z, f, hp_eq, Matrix.transpose_deimSelectionMatrix_mulVec]
    rw [deimObliqProj_eq_deimProj hInv, Matrix.deimProj_def, ← Matrix.mulVec_mulVec, hZf,
      Matrix.mulVec_zero]
  have hLHS : Matrix.qNorm 1 (f - deimObliqProj U Z *ᵥ f) = 1 := by
    rw [hPf, sub_zero, Matrix.qNorm_def, Matrix.qNormSq_one]
    simp [f, dotProduct, Fin.sum_univ_three]
  have hRHS : Matrix.qNorm 1 ((1 - U * Uᵀ) *ᵥ f) = 4 / 5 := by
    have hOrth : (1 - U * Uᵀ) *ᵥ f = ![16 / 25, -12 / 25, 0] := by
      ext i; fin_cases i <;> simp [U, f, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num
    rw [hOrth, Matrix.qNorm_def, Matrix.qNormSq_one,
      show dotProduct (![16 / 25, -12 / 25, 0] : Fin 3 → ℝ) ![16 / 25, -12 / 25, 0] =
        (4 / 5 : ℝ) ^ 2 by simp [dotProduct, Fin.sum_univ_three]; norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 3 ↦ |U i ⟨0, by decide⟩|) =
      4 / 5 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp [U] <;> norm_num)
      ((by simp [U]; norm_num : (4 / 5 : ℝ) ≤ |U 1 ⟨0, by decide⟩|).trans
        (Finset.le_sup' (f := fun i : Fin 3 ↦ |U i ⟨0, by decide⟩|) (Finset.mem_univ (1 : Fin 3))))
  have htight : Real.sqrt (1 + (3 / 4 : ℝ) ^ 2 * 2 * (3 - 2)) <
      (1 + Real.sqrt (2 * 3)) ^ (2 - 1) * (4 / 5 : ℝ)⁻¹ := by
    have hsqrt6 : (2 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hlhs : Real.sqrt (1 + (3 / 4 : ℝ) ^ 2 * 2 * (3 - 2)) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hrhs : (2 : ℝ) < (1 + Real.sqrt (2 * 3)) ^ (2 - 1) * (4 / 5 : ℝ)⁻¹ := by
      rw [show (2 * 3 : ℝ) = 6 by norm_num]; norm_num; linarith
    exact hlhs.trans hrhs
  exact ⟨hU, hp_eq, hInv, hcomp, hnorm, hW, by rw [hLHS, hnorm, hRHS]; norm_num,
    by rw [hsup]; exact htight⟩

end Witnesses

end Papers.arxiv_2104_11404

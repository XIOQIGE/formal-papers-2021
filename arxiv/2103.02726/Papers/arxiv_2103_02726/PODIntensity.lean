module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Y. Anistratov, Joseph M. Coale,
   "Implicit Methods with Reduced Memory for Thermal Radiative Transfer", arXiv:2103.02726 (v1),
   https://arxiv.org/abs/2103.02726. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# POD of the Specific Intensity

Formalization of Section 3.1 (POD of the Intensity) of Dmitriy Y. Anistratov and Joseph M. Coale,
*Implicit Methods with Reduced Memory for Thermal Radiative Transfer*, `arXiv:2103.02726v1`:

1. **Intensity Matrix Representation**: assembling a 2D discrete angular-spatial intensity grid
   function `I : Fin M → Fin J → ℝ` into the `J × M` real matrix `intensityMatrix I`, together with
   the maximum/full rank `podFullRank J M = min J M` and the rank bound
   `(intensityMatrix I).rank ≤ podFullRank J M`.
2. **Reduced SVD and Rank-`r` POD Truncation (`podRankTrunc`, `podIntensityApprox`)**: the outer
   product expansion `\hat A_I^r = ∑_{ℓ < r} λ_ℓ u_ℓ ⊗ v_ℓ^T` over any ordered thin SVD
   `D : Matrix.CompactSVD J M (min J M)`, rank bound `(podRankTrunc D r).rank ≤ r`, full-rank
   and `A.rank ≤ r` exact recovery, and the tail series `A - podRankTrunc D r`.
3. **Eckart–Young–Mirsky Spectral and Frobenius Optimality**: exact 2-norm error
   `‖A - podRankTrunc D r‖ = (A.toEuclideanLin).singularValues r` (and `D.s ⟨r, hr⟩` for
   `r < min J M`), spectral optimality `‖A - podRankTrunc D r‖ ≤ ‖A - B‖` over all matrices `B`
   of rank at most `r`, exact Frobenius tail-sum error and Frobenius optimality, rank monotonicity,
   and the entrywise `ℓ^∞` error bound `|A j m - podRankTrunc D r j m| ≤ ‖A - podRankTrunc D r‖`.
4. **Per-Group POD-I Storage Size and Concrete Non-Vacuity Witness**: the element count
   `podIntensityGroupStorage J M r = r * (J + M + 1)`, strict monotonicity in `r`, characterization
   of strict storage reduction `r * (J + M + 1) < J * M` (including the Fleck–Cummings grid
   `J = 100, M = 8, r < 8`), and a concrete positive-entry rank-2 `3 × 2` witness.

## Main declarations

- `Papers.«arxiv-2103.02726».intensityMatrix`, `Papers.«arxiv-2103.02726».podFullRank`,
  `Papers.«arxiv-2103.02726».rank_intensityMatrix_le_podFullRank`: matrix assembly of discrete
  specific
  intensity and full-rank bound `min J M`.
- `Papers.«arxiv-2103.02726».podRankTrunc`, `Papers.«arxiv-2103.02726».podIntensityApprox`,
  `Papers.«arxiv-2103.02726».podRankTrunc_zero`,
  `Papers.«arxiv-2103.02726».podRankTrunc_eq_self_of_ge`,
  `Papers.«arxiv-2103.02726».podRankTrunc_eq_self_of_rank_le`,
  `Papers.«arxiv-2103.02726».rank_podRankTrunc_le`,
  `Papers.«arxiv-2103.02726».sub_podRankTrunc_eq_sum_tail`: rank-`r` POD outer-product truncation
  and its
  basic rank and recovery properties.
- `Papers.«arxiv-2103.02726».l2_opNorm_sub_podRankTrunc`,
  `Papers.«arxiv-2103.02726».l2_opNorm_sub_podRankTrunc_of_lt`,
  `Papers.«arxiv-2103.02726».l2_opNorm_sub_podRankTrunc_le`,
  `Papers.«arxiv-2103.02726».l2_opNorm_sub_podRankTrunc_antitone`: exact spectral 2-norm error,
  Eckart–Young 2-norm optimality, and rank monotonicity.
- `Papers.«arxiv-2103.02726».frobenius_norm_sub_podRankTrunc_sq`,
  `Papers.«arxiv-2103.02726».frobenius_norm_sub_podRankTrunc_le`,
  `Papers.«arxiv-2103.02726».frobenius_norm_sub_podRankTrunc_antitone`,
  `Papers.«arxiv-2103.02726».abs_sub_podRankTrunc_le_l2_opNorm`: exact Frobenius tail error, Mirsky
  Frobenius optimality, rank monotonicity, and entrywise `ℓ^∞` bound.
- `Papers.«arxiv-2103.02726».podIntensityGroupStorage`,
  `Papers.«arxiv-2103.02726».podIntensityGroupStorage_strictMono`,
  `Papers.«arxiv-2103.02726».podIntensityGroupStorage_lt_full_iff`,
  `Papers.«arxiv-2103.02726».witnessIntensity3x2`, `Papers.«arxiv-2103.02726».witnessSVD3x2`,
  `Papers.«arxiv-2103.02726».witnessSVD3x2_isOrderedThinSVD`: per-group storage count and concrete
  `3 × 2`
  rank-2 witness.

## Source correspondence

In `IMRM-for-TRT-preprint-arXiv.tex` (Section 3.1, `\label{sec:pod}`,
lines 420–468; Section 4, lines 569–574 and 590–615):
- Intensity matrix and Eq. `\eqref{d}`: `Papers.«arxiv-2103.02726».intensityMatrix`,
  `Papers.«arxiv-2103.02726».podFullRank`,
  `Papers.«arxiv-2103.02726».rank_intensityMatrix_le_podFullRank`.
- Reduced SVD Eq. `\eqref{A-svd}` and rank-`r` POD Eq. `\eqref{POD-I}`:
  `Papers.«arxiv-2103.02726».podRankTrunc`, `Papers.«arxiv-2103.02726».podIntensityApprox`,
  `Papers.«arxiv-2103.02726».podRankTrunc_zero`,
  `Papers.«arxiv-2103.02726».podRankTrunc_eq_self_of_ge`,
  `Papers.«arxiv-2103.02726».podRankTrunc_eq_self_of_rank_le`,
  `Papers.«arxiv-2103.02726».rank_podRankTrunc_le`,
  `Papers.«arxiv-2103.02726».sub_podRankTrunc_eq_sum_tail`.
- Spectral 2-norm optimality (line 459) and Frobenius / `ℓ^∞` bounds:
  `Papers.«arxiv-2103.02726».l2_opNorm_sub_podRankTrunc`,
  `Papers.«arxiv-2103.02726».l2_opNorm_sub_podRankTrunc_of_lt`,
  `Papers.«arxiv-2103.02726».l2_opNorm_sub_podRankTrunc_le`,
  `Papers.«arxiv-2103.02726».l2_opNorm_sub_podRankTrunc_antitone`,
  `Papers.«arxiv-2103.02726».frobenius_norm_sub_podRankTrunc_sq`,
  `Papers.«arxiv-2103.02726».frobenius_norm_sub_podRankTrunc_le`,
  `Papers.«arxiv-2103.02726».frobenius_norm_sub_podRankTrunc_antitone`,
  `Papers.«arxiv-2103.02726».abs_sub_podRankTrunc_le_l2_opNorm`.
- Per-group POD-I storage `r(J + M + 1)` (line 464) and Fleck–Cummings gains (lines 590–615):
  `Papers.«arxiv-2103.02726».podIntensityGroupStorage`,
  `Papers.«arxiv-2103.02726».podIntensityGroupStorage_strictMono`,
  `Papers.«arxiv-2103.02726».podIntensityGroupStorage_lt_full_iff`,
  `Papers.«arxiv-2103.02726».podIntensityGroupStorage_lt_full_fleckCummings_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_02726

/-! ### 1. Intensity Matrix Representation -/

section IntensityMatrix

/-- Assemble a 2D discrete group intensity grid function `I : Fin M → Fin J → ℝ` (indexed by
angle `m : Fin M` and spatial cell `j : Fin J`) into the `J × M` intensity matrix
`A_I = [I_1 ... I_M]`, whose `m`-th column is the spatial vector `I m`. -/
def intensityMatrix {J M : ℕ} (I : Fin M → Fin J → ℝ) : Matrix (Fin J) (Fin M) ℝ :=
  Matrix.of fun j m ↦ I m j

/-- Definitional expansion of `Papers.«arxiv-2103.02726».intensityMatrix`. -/
theorem intensityMatrix_def {J M : ℕ} (I : Fin M → Fin J → ℝ) :
    intensityMatrix I = Matrix.of fun j m ↦ I m j := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2103.02726».intensityMatrix`. -/
@[simp, grind =]
theorem intensityMatrix_apply {J M : ℕ} (I : Fin M → Fin J → ℝ) (j : Fin J) (m : Fin M) :
    intensityMatrix I j m = I m j := rfl

/-- The `m`-th column of `intensityMatrix I` is the spatial intensity vector `I m`. -/
@[simp, grind =]
theorem intensityMatrix_col {J M : ℕ} (I : Fin M → Fin J → ℝ) (m : Fin M) :
    (intensityMatrix I).col m = I m := rfl

/-- The full (maximum possible) rank `d = min J M` of a `J × M` discrete intensity matrix. -/
def podFullRank (J M : ℕ) : ℕ := min J M

/-- Definitional expansion of `Papers.«arxiv-2103.02726».podFullRank`. -/
theorem podFullRank_def (J M : ℕ) : podFullRank J M = min J M := rfl

/-- Symmetry of `Papers.«arxiv-2103.02726».podFullRank`. -/
theorem podFullRank_comm (J M : ℕ) : podFullRank J M = podFullRank M J := min_comm J M

/-- The matrix rank of any `J × M` intensity matrix `intensityMatrix I` is at most
`podFullRank J M = min J M` (with equality for full-rank intensity matrices). -/
theorem rank_intensityMatrix_le_podFullRank {J M : ℕ} (I : Fin M → Fin J → ℝ) :
    (intensityMatrix I).rank ≤ podFullRank J M :=
  le_min (intensityMatrix I).rank_le_height (intensityMatrix I).rank_le_width

end IntensityMatrix

/-! ### 2. Reduced SVD and Rank-`r` POD Outer-Product Expansion -/

section PODExpansion

/-- Rank-`r` Proper Orthogonal Decomposition (POD) truncation of a reduced SVD
`D : Matrix.CompactSVD J M (min J M)`, given by the outer-product sum
`∑_{ℓ < r} D.s ℓ • (u_ℓ ⊗ v_ℓ^T)`. -/
def podRankTrunc {J M : ℕ} (D : Matrix.CompactSVD J M (min J M)) (r : ℕ) :
    Matrix (Fin J) (Fin M) ℝ :=
  ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (min J M) ↦ (ℓ : ℕ) < r),
    D.s ℓ • Matrix.vecMulVec (fun j ↦ D.U j ℓ) (fun m ↦ D.V m ℓ)

/-- Definitional expansion of `Papers.«arxiv-2103.02726».podRankTrunc`. -/
theorem podRankTrunc_def {J M : ℕ} (D : Matrix.CompactSVD J M (min J M)) (r : ℕ) :
    podRankTrunc D r =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (min J M) ↦ (ℓ : ℕ) < r),
        D.s ℓ • Matrix.vecMulVec (fun j ↦ D.U j ℓ) (fun m ↦ D.V m ℓ) := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2103.02726».podRankTrunc`. -/
@[simp, grind =]
theorem podRankTrunc_apply {J M : ℕ} (D : Matrix.CompactSVD J M (min J M)) (r : ℕ)
    (j : Fin J) (m : Fin M) :
    podRankTrunc D r j m =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (min J M) ↦ (ℓ : ℕ) < r),
        D.s ℓ * D.U j ℓ * D.V m ℓ := by
  rw [podRankTrunc_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ring

/-- The rank-`0` POD truncation vanishes identically. -/
@[simp, grind =]
theorem podRankTrunc_zero {J M : ℕ} (D : Matrix.CompactSVD J M (min J M)) :
    podRankTrunc D 0 = 0 := by
  rw [podRankTrunc_def]
  have hempty : Finset.univ.filter (fun ℓ : Fin (min J M) ↦ (ℓ : ℕ) < 0) = ∅ := by
    ext ℓ
    simp
  rw [hempty, Finset.sum_empty]

private lemma rank_sum_le {m n ι : Type*} [Fintype n] (s : Finset ι)
    (f : ι → Matrix m n ℝ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.rank_add_le (f a) (∑ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

/-- The rank-`r` POD truncation `podRankTrunc D r` has matrix rank at most `r`. -/
theorem rank_podRankTrunc_le {J M : ℕ} (D : Matrix.CompactSVD J M (min J M)) (r : ℕ) :
    (podRankTrunc D r).rank ≤ r := by
  rw [podRankTrunc_def]
  refine (rank_sum_le _ _).trans ?_
  calc
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (min J M) ↦ (ℓ : ℕ) < r),
        (D.s ℓ • Matrix.vecMulVec (fun j ↦ D.U j ℓ) (fun m ↦ D.V m ℓ)).rank
      ≤ ∑ _ℓ ∈ Finset.univ.filter (fun ℓ : Fin (min J M) ↦ (ℓ : ℕ) < r), 1 := by
        refine Finset.sum_le_sum fun ℓ _ ↦ ?_
        have hsmul :
            D.s ℓ • Matrix.vecMulVec (fun j ↦ D.U j ℓ) (fun m ↦ D.V m ℓ) =
              Matrix.vecMulVec (fun j ↦ D.s ℓ * D.U j ℓ) (fun m ↦ D.V m ℓ) := by
          ext j m
          simp [Matrix.vecMulVec_apply, mul_assoc]
        rw [hsmul]
        exact Matrix.rank_vecMulVec_le _ _
    _ = (Finset.univ.filter (fun ℓ : Fin (min J M) ↦ (ℓ : ℕ) < r)).card := by simp
    _ = min (min J M) r := Fin.card_filter_val_lt
    _ ≤ r := min_le_right _ _

/-- When `r ≥ min J M`, the POD truncation `podRankTrunc D r` recovers `A` exactly. -/
theorem podRankTrunc_eq_self_of_ge {J M : ℕ} {D : Matrix.CompactSVD J M (min J M)}
    {A : Matrix (Fin J) (Fin M) ℝ} (hD : D.IsOrderedThinSVD A) {r : ℕ} (hr : min J M ≤ r) :
    podRankTrunc D r = A := by
  rw [podRankTrunc_def]
  have huniv : Finset.univ.filter (fun ℓ : Fin (min J M) ↦ (ℓ : ℕ) < r) = Finset.univ := by
    ext ℓ
    simp [lt_of_lt_of_le ℓ.isLt hr]
  rw [huniv, ← hD.1.eq_sum_smul_vecMulVec]

/-- When `r ≥ A.rank`, the POD truncation `podRankTrunc D r` recovers `A` exactly. -/
theorem podRankTrunc_eq_self_of_rank_le {J M : ℕ} {D : Matrix.CompactSVD J M (min J M)}
    {A : Matrix (Fin J) (Fin M) ℝ} (hD : D.IsOrderedThinSVD A) {r : ℕ} (hr : A.rank ≤ r) :
    podRankTrunc D r = A := by
  rw [podRankTrunc_def, hD.1.eq_sum_smul_vecMulVec]
  refine Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hℓ ↦ ?_
  have hle : r ≤ (ℓ : ℕ) := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hℓ
  have hnot : ¬ (ℓ : ℕ) < A.rank := not_lt.mpr (hr.trans hle)
  have hs0 : D.s ℓ = 0 := by
    have hnpos : ¬ 0 < D.s ℓ := mt (hD.singularValues_pos_iff_lt_rank ℓ).mp hnot
    exact le_antisymm (not_lt.mp hnpos) (hD.1.2.2.1 ℓ)
  rw [hs0, zero_smul]

/-- Tail expansion of the POD approximation error:
`A - podRankTrunc D r = ∑_{ℓ ≥ r} D.s ℓ • (u_ℓ ⊗ v_ℓ^T)`. -/
theorem sub_podRankTrunc_eq_sum_tail {J M : ℕ} {D : Matrix.CompactSVD J M (min J M)}
    {A : Matrix (Fin J) (Fin M) ℝ} (hD : D.IsOrderedThinSVD A) (r : ℕ) :
    A - podRankTrunc D r =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (min J M) ↦ r ≤ (ℓ : ℕ)),
        D.s ℓ • Matrix.vecMulVec (fun j ↦ D.U j ℓ) (fun m ↦ D.V m ℓ) := by
  rw [sub_eq_iff_eq_add, hD.1.eq_sum_smul_vecMulVec, podRankTrunc_def, add_comm]
  have hnot :
      (Finset.univ.filter fun ℓ : Fin (min J M) ↦ ¬ (ℓ : ℕ) < r) =
        Finset.univ.filter fun ℓ : Fin (min J M) ↦ r ≤ (ℓ : ℕ) := by
    ext ℓ
    simp [not_lt]
  rw [← hnot]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ℓ : Fin (min J M) ↦ (ℓ : ℕ) < r)
    (fun ℓ ↦ D.s ℓ • Matrix.vecMulVec (fun j ↦ D.U j ℓ) (fun m ↦ D.V m ℓ))).symm

/-- Canonical rank-`r` POD approximation of a real `J × M` intensity matrix `A`, built from
`Matrix.canonicalThinSVD A`. -/
noncomputable def podIntensityApprox {J M : ℕ} (A : Matrix (Fin J) (Fin M) ℝ) (r : ℕ) :
    Matrix (Fin J) (Fin M) ℝ :=
  podRankTrunc (Matrix.canonicalThinSVD A) r

/-- Definitional expansion of `Papers.«arxiv-2103.02726».podIntensityApprox`. -/
theorem podIntensityApprox_def {J M : ℕ} (A : Matrix (Fin J) (Fin M) ℝ) (r : ℕ) :
    podIntensityApprox A r = podRankTrunc (Matrix.canonicalThinSVD A) r := rfl

/-- The canonical rank-`0` POD approximation is `0`. -/
@[simp, grind =]
theorem podIntensityApprox_zero {J M : ℕ} (A : Matrix (Fin J) (Fin M) ℝ) :
    podIntensityApprox A 0 = 0 :=
  podRankTrunc_zero (Matrix.canonicalThinSVD A)

/-- The canonical rank-`r` POD approximation has rank at most `r`. -/
theorem rank_podIntensityApprox_le {J M : ℕ} (A : Matrix (Fin J) (Fin M) ℝ) (r : ℕ) :
    (podIntensityApprox A r).rank ≤ r :=
  rank_podRankTrunc_le (Matrix.canonicalThinSVD A) r

/-- When `r ≥ min J M`, `podIntensityApprox A r = A`. -/
theorem podIntensityApprox_eq_self_of_ge {J M : ℕ} (A : Matrix (Fin J) (Fin M) ℝ) {r : ℕ}
    (hr : min J M ≤ r) : podIntensityApprox A r = A :=
  podRankTrunc_eq_self_of_ge (Matrix.isOrderedThinSVD_canonicalThinSVD A) hr

/-- When `r ≥ A.rank`, `podIntensityApprox A r = A`. -/
theorem podIntensityApprox_eq_self_of_rank_le {J M : ℕ} (A : Matrix (Fin J) (Fin M) ℝ) {r : ℕ}
    (hr : A.rank ≤ r) : podIntensityApprox A r = A :=
  podRankTrunc_eq_self_of_rank_le (Matrix.isOrderedThinSVD_canonicalThinSVD A) hr

end PODExpansion

/-! ### 3. Spectral 2-Norm Error and Eckart–Young Optimality -/

section SpectralOptimality

private def tailCompactSVD {J M : ℕ} (D : Matrix.CompactSVD J M (min J M)) (r : ℕ) :
    Matrix.CompactSVD J M (min J M) :=
  ⟨D.U, fun ℓ ↦ if r ≤ (ℓ : ℕ) then D.s ℓ else 0, D.V⟩

private lemma isCompactSVD_tailCompactSVD {J M : ℕ} {D : Matrix.CompactSVD J M (min J M)}
    {A : Matrix (Fin J) (Fin M) ℝ} (hD : D.IsOrderedThinSVD A) (r : ℕ) :
    (tailCompactSVD D r).IsCompactSVD (A - podRankTrunc D r) := by
  refine (Matrix.CompactSVD.isCompactSVD_def _ _).mpr ⟨hD.1.1, hD.1.2.1, fun ℓ ↦ ?_, ?_⟩
  · dsimp [tailCompactSVD]
    split_ifs
    · exact hD.1.2.2.1 ℓ
    · exact le_rfl
  · rw [Matrix.CompactSVD.eval_eq_sum_vecMulVec, sub_podRankTrunc_eq_sum_tail hD r]
    dsimp [tailCompactSVD]
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    split_ifs <;> simp

private def shiftRightEquiv (d r : ℕ) (hr : r < d) : Fin d ≃ Fin d where
  toFun k := ⟨((k : ℕ) + r) % d, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le r) hr)⟩
  invFun k := ⟨((k : ℕ) + (d - r)) % d, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le r) hr)⟩
  left_inv k := by
    apply Fin.ext
    dsimp
    rw [Nat.mod_add_mod, show (k : ℕ) + r + (d - r) = (k : ℕ) + d by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  right_inv k := by
    apply Fin.ext
    dsimp
    rw [Nat.mod_add_mod, show (k : ℕ) + (d - r) + r = (k : ℕ) + d by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

private lemma isOrthonormalCols_submatrix_equiv {m d : ℕ} {Q : Matrix (Fin m) (Fin d) ℝ}
    (hQ : Q.IsOrthonormalCols) (π : Fin d ≃ Fin d) :
    (Q.submatrix id π).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  have hab := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hQ) (π a)) (π b)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, π.apply_eq_iff_eq] using hab

private lemma exists_orderedThinSVD_tail_of_lt {J M : ℕ} {D : Matrix.CompactSVD J M (min J M)}
    {A : Matrix (Fin J) (Fin M) ℝ} (hD : D.IsOrderedThinSVD A) {r : ℕ}
    (hr : r < min J M) :
    ∃ D' : Matrix.CompactSVD J M (min J M),
      D'.IsOrderedThinSVD (A - podRankTrunc D r) ∧
      D'.s ⟨0, lt_of_le_of_lt (Nat.zero_le r) hr⟩ = D.s ⟨r, hr⟩ := by
  let π := shiftRightEquiv (min J M) r hr
  let sTail : Fin (min J M) → ℝ := fun ℓ ↦ if r ≤ (ℓ : ℕ) then D.s ℓ else 0
  let D' : Matrix.CompactSVD J M (min J M) :=
    ⟨D.U.submatrix id π, sTail ∘ π, D.V.submatrix id π⟩
  have htail := isCompactSVD_tailCompactSVD hD r
  have hD'compact : D'.IsCompactSVD (A - podRankTrunc D r) := by
    refine (Matrix.CompactSVD.isCompactSVD_def _ _).mpr
      ⟨isOrthonormalCols_submatrix_equiv hD.1.1 π,
        isOrthonormalCols_submatrix_equiv hD.1.2.1 π, fun k ↦ ?_, ?_⟩
    · exact htail.2.2.1 (π k)
    · rw [htail.2.2.2, Matrix.CompactSVD.eval_eq_sum_vecMulVec,
        Matrix.CompactSVD.eval_eq_sum_vecMulVec]
      symm
      refine Fintype.sum_equiv π _ _ fun k ↦ ?_
      simp [D', tailCompactSVD, sTail]
  have hs_apply (k : Fin (min J M)) :
      D'.s k = if h : (k : ℕ) + r < min J M then D.s ⟨(k : ℕ) + r, h⟩ else 0 := by
    change sTail (π k) = _
    have hval : (π k : ℕ) = ((k : ℕ) + r) % min J M := rfl
    by_cases hk : (k : ℕ) + r < min J M
    · have hmod : (π k : ℕ) = (k : ℕ) + r := hval.trans (Nat.mod_eq_of_lt hk)
      have hrle : r ≤ (π k : ℕ) := by omega
      rw [dite_eq_left hk]
      dsimp [sTail]
      rw [ite_eq_left hrle]
      congr 1
      exact Fin.ext hmod
    · have hk_ge : min J M ≤ (k : ℕ) + r := Nat.le_of_not_lt hk
      have hmod : (π k : ℕ) = (k : ℕ) + r - min J M := by
        rw [hval, Nat.mod_eq_sub_mod hk_ge, Nat.mod_eq_of_lt (by omega)]
      have hnle : ¬ r ≤ (π k : ℕ) := by omega
      rw [dite_eq_right hk]
      dsimp [sTail]
      rw [ite_eq_right hnle]
  have hanti : Antitone D'.s := by
    intro k₁ k₂ hk
    rw [hs_apply k₁, hs_apply k₂]
    split_ifs with hk2 hk1 hk1'
    · exact hD.2 (Nat.add_le_add_right hk r)
    · exact absurd (lt_of_le_of_lt (Nat.add_le_add_right hk r) hk2) hk1
    · exact hD.1.2.2.1 _
    · exact le_rfl
  have hs0 : D'.s ⟨0, lt_of_le_of_lt (Nat.zero_le r) hr⟩ = D.s ⟨r, hr⟩ := by
    rw [hs_apply, dite_eq_left (by simpa using hr)]
    congr 1
    exact Fin.ext (Nat.zero_add r)
  exact ⟨D', ⟨hD'compact, hanti⟩, hs0⟩

open scoped Matrix.Norms.L2Operator in
/-- When `r < min J M`, the spectral 2-norm error of `podRankTrunc D r` equals the `(r + 1)`-th
(zero-indexed `r`-th) singular value `D.s ⟨r, hr⟩`. -/
theorem l2_opNorm_sub_podRankTrunc_of_lt {J M : ℕ} {D : Matrix.CompactSVD J M (min J M)}
    {A : Matrix (Fin J) (Fin M) ℝ} (hD : D.IsOrderedThinSVD A) {r : ℕ} (hr : r < min J M) :
    ‖A - podRankTrunc D r‖ = D.s ⟨r, hr⟩ := by
  obtain ⟨D', hD', hs0⟩ := exists_orderedThinSVD_tail_of_lt hD hr
  have h0 : 0 < min J M := lt_of_le_of_lt (Nat.zero_le r) hr
  rw [Matrix.l2_opNorm_def]
  change ‖(A - podRankTrunc D r).toEuclideanLin.toContinuousLinearMap‖ = D.s ⟨r, hr⟩
  rw [← hD'.singularValues_zero_eq_l2_opNorm h0, hs0]

open scoped Matrix.Norms.L2Operator in
/-- When `min J M ≤ r`, the spectral 2-norm error of `podRankTrunc D r` is `0`. -/
theorem l2_opNorm_sub_podRankTrunc_of_ge {J M : ℕ} {D : Matrix.CompactSVD J M (min J M)}
    {A : Matrix (Fin J) (Fin M) ℝ} (hD : D.IsOrderedThinSVD A) {r : ℕ} (hr : min J M ≤ r) :
    ‖A - podRankTrunc D r‖ = 0 := by
  rw [podRankTrunc_eq_self_of_ge hD hr, sub_self, norm_zero]

open scoped Matrix.Norms.L2Operator in
/-- Exact spectral 2-norm error formula for any rank-`r` POD truncation `podRankTrunc D r`:
`‖A - podRankTrunc D r‖ = (A.toEuclideanLin).singularValues r` for all `r : ℕ`. -/
theorem l2_opNorm_sub_podRankTrunc {J M : ℕ} {D : Matrix.CompactSVD J M (min J M)}
    {A : Matrix (Fin J) (Fin M) ℝ} (hD : D.IsOrderedThinSVD A) (r : ℕ) :
    ‖A - podRankTrunc D r‖ = (A.toEuclideanLin).singularValues r := by
  rcases lt_or_ge r (min J M) with hr | hr
  · rw [l2_opNorm_sub_podRankTrunc_of_lt hD hr, hD.singularValues_eq ⟨r, hr⟩]
  · rw [l2_opNorm_sub_podRankTrunc_of_ge hD hr]
    symm
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact (le_min A.rank_le_height A.rank_le_width).trans hr

open scoped Matrix.Norms.L2Operator in
/-- **Eckart–Young Theorem (spectral 2-norm optimality of POD-I)**: for every ordered thin SVD `D`
of `A`, every `r : ℕ`, and every `J × M` matrix `B` of rank at most `r`,
`‖A - podRankTrunc D r‖ ≤ ‖A - B‖`. -/
theorem l2_opNorm_sub_podRankTrunc_le {J M : ℕ} {D : Matrix.CompactSVD J M (min J M)}
    {A : Matrix (Fin J) (Fin M) ℝ} (hD : D.IsOrderedThinSVD A) {r : ℕ}
    {B : Matrix (Fin J) (Fin M) ℝ} (hB : B.rank ≤ r) :
    ‖A - podRankTrunc D r‖ ≤ ‖A - B‖ := by
  let T := A.toEuclideanLin.toContinuousLinearMap
  let R := B.toEuclideanLin.toContinuousLinearMap
  have hR : (R : EuclideanSpace ℝ (Fin M) →ₗ[ℝ] EuclideanSpace ℝ (Fin J)).rank ≤ r := by
    rw [LinearMap.coe_toContinuousLinearMap, LinearMap.rank, ← Module.finrank_eq_rank,
      ← B.rank_eq_finrank_range_toEuclideanLin]
    exact_mod_cast hB
  have hT := T.singularValue_eq_linearMap_singularValues r
  rw [LinearMap.coe_toContinuousLinearMap] at hT
  rw [l2_opNorm_sub_podRankTrunc hD r, ← hT]
  have hle : (T.singularValue r : ℝ) ≤ ‖T - R‖ := T.singularValue_le_nnnorm_sub hR
  refine hle.trans_eq ?_
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, map_sub]
  rfl

open scoped Matrix.Norms.L2Operator in
/-- Monotonicity of the spectral 2-norm POD error in the truncation rank `r`:
if `r₁ ≤ r₂`, then `‖A - podRankTrunc D r₂‖ ≤ ‖A - podRankTrunc D r₁‖`. -/
theorem l2_opNorm_sub_podRankTrunc_antitone {J M : ℕ} {D : Matrix.CompactSVD J M (min J M)}
    {A : Matrix (Fin J) (Fin M) ℝ} (hD : D.IsOrderedThinSVD A) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    ‖A - podRankTrunc D r₂‖ ≤ ‖A - podRankTrunc D r₁‖ :=
  l2_opNorm_sub_podRankTrunc_le hD ((rank_podRankTrunc_le D r₁).trans h)

open scoped Matrix.Norms.L2Operator in
/-- Exact spectral 2-norm error for the canonical POD approximant `podIntensityApprox A r`. -/
theorem l2_opNorm_sub_podIntensityApprox {J M : ℕ} (A : Matrix (Fin J) (Fin M) ℝ) (r : ℕ) :
    ‖A - podIntensityApprox A r‖ = (A.toEuclideanLin).singularValues r :=
  l2_opNorm_sub_podRankTrunc (Matrix.isOrderedThinSVD_canonicalThinSVD A) r

open scoped Matrix.Norms.L2Operator in
/-- **Eckart–Young 2-norm optimality** for the canonical POD approximant
`podIntensityApprox A r`. -/
theorem l2_opNorm_sub_podIntensityApprox_le {J M : ℕ} (A : Matrix (Fin J) (Fin M) ℝ) {r : ℕ}
    {B : Matrix (Fin J) (Fin M) ℝ} (hB : B.rank ≤ r) :
    ‖A - podIntensityApprox A r‖ ≤ ‖A - B‖ :=
  l2_opNorm_sub_podRankTrunc_le (Matrix.isOrderedThinSVD_canonicalThinSVD A) hB

end SpectralOptimality

/-! ### 4. Frobenius Optimality and Entrywise Error Bounds -/

section FrobeniusAndEntrywise

/-- Exact squared Frobenius error of the rank-`r` POD truncation `podRankTrunc D r`:
the sum of squared entrywise residuals equals the tail sum of squared singular values
`∑_{ℓ ≥ r} D.s ℓ ^ 2`. -/
theorem frobenius_norm_sub_podRankTrunc_sq {J M : ℕ} {D : Matrix.CompactSVD J M (min J M)}
    {A : Matrix (Fin J) (Fin M) ℝ} (hD : D.IsOrderedThinSVD A) (r : ℕ) :
    ∑ j : Fin J, ∑ m : Fin M, (A j m - podRankTrunc D r j m) ^ 2 =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (min J M) ↦ r ≤ (ℓ : ℕ)), D.s ℓ ^ 2 := by
  have htail := isCompactSVD_tailCompactSVD hD r
  have hsum := htail.sum_sq_eq_sum_sq_entries
  dsimp [tailCompactSVD] at hsum
  rw [← hsum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs <;> simp

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm form of the exact squared error `‖A - podRankTrunc D r‖ ^ 2`. -/
theorem frobenius_norm_sub_podRankTrunc_norm_sq {J M : ℕ} {D : Matrix.CompactSVD J M (min J M)}
    {A : Matrix (Fin J) (Fin M) ℝ} (hD : D.IsOrderedThinSVD A) (r : ℕ) :
    ‖A - podRankTrunc D r‖ ^ 2 =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (min J M) ↦ r ≤ (ℓ : ℕ)), D.s ℓ ^ 2 := by
  have hF : ‖A - podRankTrunc D r‖ ^ 2 =
      ∑ j : Fin J, ∑ m : Fin M, (A j m - podRankTrunc D r j m) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp [sq]
  rw [hF, frobenius_norm_sub_podRankTrunc_sq hD r]

open scoped Matrix.Norms.Frobenius in
/-- **Eckart–Young–Mirsky Theorem (Frobenius optimality of POD-I)**: for every ordered thin SVD
`D` of `A`, every `r : ℕ`, and every `J × M` matrix `B` of rank at most `r`,
`‖A - podRankTrunc D r‖ ≤ ‖A - B‖` in the Frobenius norm. -/
theorem frobenius_norm_sub_podRankTrunc_le {J M : ℕ} {D : Matrix.CompactSVD J M (min J M)}
    {A : Matrix (Fin J) (Fin M) ℝ} (hD : D.IsOrderedThinSVD A) {r : ℕ}
    {B : Matrix (Fin J) (Fin M) ℝ} (hB : B.rank ≤ r) :
    ‖A - podRankTrunc D r‖ ≤ ‖A - B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_podRankTrunc_norm_sq hD r]
  have hcard : min (Fintype.card (Fin M)) (Fintype.card (Fin J)) = min J M := by
    rw [Fintype.card_fin, Fintype.card_fin, min_comm]
  have htail :
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (min J M) ↦ r ≤ (ℓ : ℕ)), D.s ℓ ^ 2 =
        ∑ ℓ ∈ Finset.univ.filter
            (fun ℓ : Fin (min (Fintype.card (Fin M)) (Fintype.card (Fin J))) ↦ r ≤ (ℓ : ℕ)),
          ((A.toEuclideanLin).singularValues ℓ) ^ 2 := by
    refine Finset.sum_bij (fun ℓ _ ↦ Fin.cast hcard.symm ℓ) ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] using hℓ
    · intro ℓ₁ _ ℓ₂ _ h
      exact Fin.ext
        (congrArg (Fin.val : Fin (min (Fintype.card (Fin M)) (Fintype.card (Fin J))) → ℕ) h)
    · intro ℓ hℓ
      refine ⟨Fin.cast hcard ℓ, ?_, Fin.ext rfl⟩
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] using hℓ
    · intro ℓ _
      rw [hD.singularValues_eq ℓ]
      rfl
  rw [htail]
  exact Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le A hB

open scoped Matrix.Norms.Frobenius in
/-- Monotonicity of the Frobenius POD error in the truncation rank `r`:
if `r₁ ≤ r₂`, then `‖A - podRankTrunc D r₂‖ ≤ ‖A - podRankTrunc D r₁‖`. -/
theorem frobenius_norm_sub_podRankTrunc_antitone {J M : ℕ} {D : Matrix.CompactSVD J M (min J M)}
    {A : Matrix (Fin J) (Fin M) ℝ} (hD : D.IsOrderedThinSVD A) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    ‖A - podRankTrunc D r₂‖ ≤ ‖A - podRankTrunc D r₁‖ :=
  frobenius_norm_sub_podRankTrunc_le hD ((rank_podRankTrunc_le D r₁).trans h)

open scoped Matrix.Norms.Frobenius in
/-- **Mirsky Frobenius optimality** for the canonical POD approximant `podIntensityApprox A r`. -/
theorem frobenius_norm_sub_podIntensityApprox_le {J M : ℕ} (A : Matrix (Fin J) (Fin M) ℝ) {r : ℕ}
    {B : Matrix (Fin J) (Fin M) ℝ} (hB : B.rank ≤ r) :
    ‖A - podIntensityApprox A r‖ ≤ ‖A - B‖ :=
  frobenius_norm_sub_podRankTrunc_le (Matrix.isOrderedThinSVD_canonicalThinSVD A) hB

open scoped Matrix.Norms.L2Operator in
/-- Entrywise `ℓ^∞` error bound by the spectral 2-norm error:
`|A j m - podRankTrunc D r j m| ≤ ‖A - podRankTrunc D r‖`. -/
theorem abs_sub_podRankTrunc_le_l2_opNorm {J M : ℕ} (D : Matrix.CompactSVD J M (min J M))
    (A : Matrix (Fin J) (Fin M) ℝ) (r : ℕ) (j : Fin J) (m : Fin M) :
    |A j m - podRankTrunc D r j m| ≤ ‖A - podRankTrunc D r‖ := by
  let E := A - podRankTrunc D r
  let x : EuclideanSpace ℝ (Fin M) := EuclideanSpace.single m (1 : ℝ)
  have hx : ‖x‖ = 1 := by simp [x, PiLp.norm_single]
  have hentry : E.toEuclideanLin x j = A j m - podRankTrunc D r j m := by
    simp [E, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  calc |A j m - podRankTrunc D r j m| = ‖E.toEuclideanLin x j‖ := by rw [hentry, Real.norm_eq_abs]
    _ ≤ ‖E.toEuclideanLin x‖ := PiLp.norm_apply_le _ j
    _ ≤ ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) E‖ * ‖x‖ :=
        ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) E).le_opNorm x
    _ = ‖A - podRankTrunc D r‖ := by rw [hx, mul_one, ← Matrix.l2_opNorm_def]

open scoped Matrix.Norms.L2Operator in
/-- Entrywise `ℓ^∞` error bound for `podRankTrunc D r` in terms of the singular value `D.s ⟨r, hr⟩`
when `r < min J M`. -/
theorem abs_sub_podRankTrunc_le_singularValue {J M : ℕ} {D : Matrix.CompactSVD J M (min J M)}
    {A : Matrix (Fin J) (Fin M) ℝ} (hD : D.IsOrderedThinSVD A) {r : ℕ} (hr : r < min J M)
    (j : Fin J) (m : Fin M) :
    |A j m - podRankTrunc D r j m| ≤ D.s ⟨r, hr⟩ :=
  (abs_sub_podRankTrunc_le_l2_opNorm D A r j m).trans_eq (l2_opNorm_sub_podRankTrunc_of_lt hD hr)

end FrobeniusAndEntrywise

/-! ### 5. Per-Group Storage Size and Concrete Non-Vacuity Witness -/

section StorageAndWitness

/-- Per-group storage element count `r * (J + M + 1)` required by rank-`r` POD of the intensity on
a mesh of `J` spatial cells and `M` angular directions (`r` singular values, `r` left vectors in
`ℝ^J`, and `r` right vectors in `ℝ^M`). -/
def podIntensityGroupStorage (J M r : ℕ) : ℕ := r * (J + M + 1)

/-- Definitional expansion of `Papers.«arxiv-2103.02726».podIntensityGroupStorage`. -/
theorem podIntensityGroupStorage_def (J M r : ℕ) :
    podIntensityGroupStorage J M r = r * (J + M + 1) := rfl

/-- Zero-rank POD requires zero storage elements. -/
@[simp, grind =]
theorem podIntensityGroupStorage_zero (J M : ℕ) :
    podIntensityGroupStorage J M 0 = 0 := by simp [podIntensityGroupStorage_def]

/-- Incrementing the POD rank by one increases storage by `J + M + 1` elements. -/
theorem podIntensityGroupStorage_succ (J M r : ℕ) :
    podIntensityGroupStorage J M (r + 1) = podIntensityGroupStorage J M r + (J + M + 1) := by
  simp only [podIntensityGroupStorage_def, Nat.add_mul, Nat.one_mul]

/-- For fixed grid dimensions `J, M`, `podIntensityGroupStorage J M` is strictly monotone in the
POD rank `r` (since `0 < J + M + 1`). -/
theorem podIntensityGroupStorage_strictMono (J M : ℕ) :
    StrictMono (podIntensityGroupStorage J M) :=
  fun _ _ h ↦ Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos _)

/-- Characterization of when rank-`r` POD uses strictly fewer storage elements per group than
storing the full `J × M` intensity matrix. -/
theorem podIntensityGroupStorage_lt_full_iff (J M r : ℕ) :
    podIntensityGroupStorage J M r < J * M ↔ r * (J + M + 1) < J * M :=
  Iff.rfl

/-- Exact rank threshold characterization for strict per-group memory reduction via POD-I:
`podIntensityGroupStorage J M r < J * M ↔ r < (J * M + J + M) / (J + M + 1)`. -/
theorem podIntensityGroupStorage_lt_full_iff_lt_div (J M r : ℕ) :
    podIntensityGroupStorage J M r < J * M ↔ r < (J * M + J + M) / (J + M + 1) := by
  rw [podIntensityGroupStorage_lt_full_iff]
  have hd : 0 < J + M + 1 := Nat.succ_pos _
  rcases Nat.eq_zero_or_pos (J * M) with hJM | hJM
  · simp [hJM, Nat.div_eq_of_lt (Nat.lt_succ_self (J + M))]
  · have hlt : r * (J + M + 1) < J * M ↔ r * (J + M + 1) ≤ J * M - 1 :=
      Nat.lt_iff_le_pred hJM
    have hdiv : (J * M + J + M) / (J + M + 1) = (J * M - 1) / (J + M + 1) + 1 := by
      have hadd : J * M + J + M = (J * M - 1) + 1 * (J + M + 1) := by omega
      rw [hadd, Nat.add_mul_div_right _ _ hd]
    rw [hlt, hdiv, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd]

/-- On the Fleck–Cummings test grid (`J = 100` spatial cells, `M = 8` angles), POD-I achieves
strict per-group storage savings precisely for ranks `r < 8` (`r = 0, ..., 7`). -/
theorem podIntensityGroupStorage_lt_full_fleckCummings_iff (r : ℕ) :
    podIntensityGroupStorage 100 8 r < 100 * 8 ↔ r < 8 := by
  rw [podIntensityGroupStorage_lt_full_iff]
  omega

/-- Concrete `3 × 2` positive discrete intensity field (`M = 2` angles, `J = 3` spatial cells),
whose assembled matrix is `[[13, 16], [22, 4], [2, 14]]` with singular values `30` and `15`. -/
def witnessIntensity3x2 : Fin 2 → Fin 3 → ℝ
  | 0, 0 => 13
  | 0, 1 => 22
  | 0, 2 => 2
  | 1, 0 => 16
  | 1, 1 => 4
  | 1, 2 => 14

/-- Concrete ordered thin SVD `Matrix.CompactSVD 3 2 (min 3 2)` for
`intensityMatrix witnessIntensity3x2`, with left singular vectors
`(2/3, 2/3, 1/3)` and `(1/3, -2/3, 2/3)`, singular values `30 > 15`, and right singular vectors
`(4/5, 3/5)` and `(-3/5, 4/5)`. -/
noncomputable def witnessSVD3x2 : Matrix.CompactSVD 3 2 (min 3 2) where
  U := Matrix.of fun j ℓ ↦
    if (ℓ : ℕ) = 0 then
      (if (j : ℕ) = 0 then (2 : ℝ) / 3 else if (j : ℕ) = 1 then 2 / 3 else 1 / 3)
    else
      (if (j : ℕ) = 0 then (1 : ℝ) / 3 else if (j : ℕ) = 1 then -2 / 3 else 2 / 3)
  s := fun ℓ ↦ if (ℓ : ℕ) = 0 then 30 else 15
  V := Matrix.of fun m ℓ ↦
    if (ℓ : ℕ) = 0 then (if (m : ℕ) = 0 then (4 : ℝ) / 5 else 3 / 5)
    else (if (m : ℕ) = 0 then (-3 : ℝ) / 5 else 4 / 5)

/-- `witnessSVD3x2` is a valid ordered thin SVD of `intensityMatrix witnessIntensity3x2`. -/
theorem witnessSVD3x2_isOrderedThinSVD :
    witnessSVD3x2.IsOrderedThinSVD (intensityMatrix witnessIntensity3x2) := by
  rw [Matrix.CompactSVD.isOrderedThinSVD_iff, Matrix.CompactSVD.isCompactSVD_iff]
  refine ⟨⟨?_, ?_, fun ℓ ↦ ?_, ?_⟩, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [witnessSVD3x2, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [witnessSVD3x2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · fin_cases ℓ <;> simp [witnessSVD3x2]
  · ext j m
    rw [Matrix.CompactSVD.eval_apply]
    change intensityMatrix witnessIntensity3x2 j m =
      ∑ k : Fin 2, witnessSVD3x2.U j k * witnessSVD3x2.s k * witnessSVD3x2.V m k
    rw [Fin.sum_univ_two]
    fin_cases j <;> fin_cases m <;>
      simp [witnessSVD3x2, witnessIntensity3x2] <;> norm_num
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [witnessSVD3x2]; norm_num

/-- `intensityMatrix witnessIntensity3x2` has full rank `podFullRank 3 2 = 2`. -/
theorem rank_intensityMatrix_witness3x2 :
    (intensityMatrix witnessIntensity3x2).rank = podFullRank 3 2 := by
  have hcard := witnessSVD3x2_isOrderedThinSVD.card_pos_eq_rank
  have hfilt :
      (Finset.univ.filter fun ℓ : Fin (min 3 2) ↦ 0 < witnessSVD3x2.s ℓ) = Finset.univ := by
    ext ℓ
    fin_cases ℓ <;> simp [witnessSVD3x2]
  rw [hfilt, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

open scoped Matrix.Norms.L2Operator in
/-- Joint non-vacuity check on `witnessIntensity3x2` and `witnessSVD3x2`:
rank-0 truncation vanishes, rank-1 truncation has rank `1` and positive 2-norm error
`witnessSVD3x2.s ⟨1, _⟩ = 15`, and rank-2 truncation recovers `intensityMatrix witnessIntensity3x2`
with zero error. -/
theorem witness3x2_pod_summary :
    podRankTrunc witnessSVD3x2 0 = 0 ∧
      (podRankTrunc witnessSVD3x2 1).rank = 1 ∧
      0 < witnessSVD3x2.s ⟨1, by decide⟩ ∧
      ‖intensityMatrix witnessIntensity3x2 - podRankTrunc witnessSVD3x2 1‖ =
        witnessSVD3x2.s ⟨1, by decide⟩ ∧
      podRankTrunc witnessSVD3x2 2 = intensityMatrix witnessIntensity3x2 ∧
      ‖intensityMatrix witnessIntensity3x2 - podRankTrunc witnessSVD3x2 2‖ = 0 := by
  have hSVD := witnessSVD3x2_isOrderedThinSVD
  have hrank1 : (podRankTrunc witnessSVD3x2 1).rank = 1 := by
    refine le_antisymm (rank_podRankTrunc_le witnessSVD3x2 1) ?_
    by_contra hlt
    have h0 : (podRankTrunc witnessSVD3x2 1).rank = 0 := by omega
    have hzero : podRankTrunc witnessSVD3x2 1 = 0 := by
      have hbot : LinearMap.range (podRankTrunc witnessSVD3x2 1).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp h0
      have hlin : (podRankTrunc witnessSVD3x2 1).mulVecLin = 0 :=
        LinearMap.range_eq_bot.mp hbot
      ext j m
      have hm := congrFun (DFunLike.congr_fun hlin (Pi.single m (1 : ℝ))) j
      simpa using hm
    have h00 := congrFun (congrFun hzero 0) 0
    simp only [podRankTrunc_apply, Matrix.zero_apply] at h00
    have hsum :
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (min 3 2) ↦ (ℓ : ℕ) < 1),
          witnessSVD3x2.s ℓ * witnessSVD3x2.U 0 ℓ * witnessSVD3x2.V 0 ℓ = 16 := by
      have hsingle :
          Finset.univ.filter (fun ℓ : Fin (min 3 2) ↦ (ℓ : ℕ) < 1) = {⟨0, by decide⟩} := by
        ext ℓ
        fin_cases ℓ <;> simp
      rw [hsingle, Finset.sum_singleton]
      simp [witnessSVD3x2]
      norm_num
    linarith
  have hs1 : 0 < witnessSVD3x2.s ⟨1, by decide⟩ := by
    simp [witnessSVD3x2]
  refine ⟨podRankTrunc_zero witnessSVD3x2, hrank1, hs1,
    l2_opNorm_sub_podRankTrunc_of_lt hSVD (by decide),
    podRankTrunc_eq_self_of_ge hSVD (by decide),
    l2_opNorm_sub_podRankTrunc_of_ge hSVD (by decide)⟩

end StorageAndWitness

end Papers.arxiv_2103_02726

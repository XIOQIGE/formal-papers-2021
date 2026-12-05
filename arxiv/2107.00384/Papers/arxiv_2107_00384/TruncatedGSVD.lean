module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A Buccini, P Díaz de Alba, "A variational
   non-linear constrained model for the inversion of FDEM data*", arXiv:2107.00384,
   https://arxiv.org/abs/2107.00384, DOI: https://doi.org/10.1088/1361-6420/ac3c54. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GeneralizedSVD
public import Papers.arxiv_2107_00384.GaussNewton

/-!
# Constrained Least Squares, Truncated Paige–Saunders GSVD, and Armijo Line Search

This module formalizes the constrained least-squares formulation, the untruncated and truncated
Paige–Saunders generalized singular value decomposition (TGSVD) Gauss–Newton steps, the signed
integer disproofs for the source TGSVD dimension and parameter-range formulas, and the
open-orthant Armijo–Goldstein line-search existence guarantees for A. Buccini and P. Díaz de Alba,
*A variational non-linear constrained model for the inversion of FDEM data*
(`paper.tex`, Section 4.1 and Algorithm 1).

## Main declarations

* **Constrained least squares and untruncated Paige–Saunders GSVD**:
  `IsNullSpaceMin`, `isNullSpaceMin_iff_normalEq`, `rank_stackRows_eq_of_ker_disjoint`,
  `isNullSpaceMin_of_paigeSaundersGSVD_equivM`, `exists_isNullSpaceMin_paigeSaundersGSVD`,
  `existsUnique_isNullSpaceMin_of_ker_disjoint`.
* **Truncated Paige–Saunders GSVD step and spectral filtering**:
  `paigeSaundersTGSVDCoord`, `paigeSaundersTGSVDStep`, `paigeSaundersTGSVDStep_eq_sum_cols`,
  `paigeSaundersTGSVDCoord_of_le`, `isNullSpaceMin_paigeSaundersTGSVDStep_full`,
  `euclidNormSq_mulVec_paigeSaundersTGSVDStep_mono`,
  `euclidNormSq_mulVec_paigeSaundersTGSVDStep_eq_neg_dotProduct`,
  `exists_paigeSaundersTGSVD_augmentedJacobian`.
* **Source Erratum 2 disproofs over signed integers**:
  `erratum_tgsvd_dimension_mismatch`, `erratum_tgsvd_index_range_empty`,
  `erratum_tgsvd_empty_sum_vs_true_min`.
* **Armijo–Goldstein damped step and joint witness**:
  `exists_armijo_pos_step_colConePos`, `exists_armijo_pos_step_normalEq`,
  `exists_armijo_pos_step_paigeSaundersTGSVDStep`, `exists_gaussNewton_step_witness`.

## Source correspondence

* `paper.tex`:
  - `\label{eq:q}`: `IsNullSpaceMin`, `isNullSpaceMin_iff_normalEq`,
    `rank_stackRows_eq_of_ker_disjoint`, `isNullSpaceMin_of_paigeSaundersGSVD_equivM`,
    `exists_isNullSpaceMin_paigeSaundersGSVD`, `existsUnique_isNullSpaceMin_of_ker_disjoint`.
  - `\label{eq:qGSVD}` and `\label{algo:final}`: `paigeSaundersTGSVDCoord`,
    `paigeSaundersTGSVDStep`, `paigeSaundersTGSVDStep_eq_sum_cols`,
    `isNullSpaceMin_paigeSaundersTGSVDStep_full`,
    `euclidNormSq_mulVec_paigeSaundersTGSVDStep_mono`,
    `euclidNormSq_mulVec_paigeSaundersTGSVDStep_eq_neg_dotProduct`,
    `exists_paigeSaundersTGSVD_augmentedJacobian`, `erratum_tgsvd_dimension_mismatch`,
    `erratum_tgsvd_index_range_empty`, `erratum_tgsvd_empty_sum_vs_true_min`.
  - `\label{eq:alphal}` and `\label{algo:final}`: `exists_armijo_pos_step_colConePos`,
    `exists_armijo_pos_step_normalEq`, `exists_armijo_pos_step_paigeSaundersTGSVDStep`,
    `exists_gaussNewton_step_witness`.

## Formalization notes

* **Erratum 2 (TGSVD dimension and index-range errors)**:
  `paper.tex` lines 381–403, 424–439, and 532 assign ambient
  dimension `2n` to `L̂ ∈ ℝ^{p × 2n}` and `S ⊆ ℝ^{2n}` for conductivity steps `q ∈ ℝ^n`
  (`erratum_tgsvd_dimension_mismatch`), and state the TGSVD truncation parameter range
  `1 ≤ ℓ ≤ κ + p - 2n`, which is empty over `ℤ` whenever `p ≤ n` and `κ ≤ n`
  (`erratum_tgsvd_index_range_empty`, `erratum_tgsvd_empty_sum_vs_true_min`).
  `paigeSaundersTGSVDCoord` and `paigeSaundersTGSVDStep` formalize the repaired `ℝ^n` truncated
  Paige–Saunders GSVD step parameterized by retained generalized singular component count `ℓ : ℕ`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2107_00384

/-! ### Section 1: Constrained least squares and untruncated Paige–Saunders GSVD -/

section ConstrainedLeastSquaresGSVD

/-- Variational characterization of the seminorm-constrained least-squares problem:
`q` minimizes `euclidNormSq (L *ᵥ q)` among all least-squares minimizers of `A q ≈ -r`. -/
def IsNullSpaceMin {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin p) (Fin n) ℝ)
    (r : Fin m → ℝ) (q : Fin n → ℝ) : Prop :=
  A.IsLeastSquaresSol (WithLp.toLp 2 (-r)) (WithLp.toLp 2 q) ∧
    ∀ q', A.IsLeastSquaresSol (WithLp.toLp 2 (-r)) (WithLp.toLp 2 q') →
      euclidNormSq (L *ᵥ q) ≤ euclidNormSq (L *ᵥ q')

/-- Definitional unfolding of `IsNullSpaceMin`. -/
theorem isNullSpaceMin_def {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (r : Fin m → ℝ) (q : Fin n → ℝ) :
    IsNullSpaceMin A L r q ↔
      (A.IsLeastSquaresSol (WithLp.toLp 2 (-r)) (WithLp.toLp 2 q) ∧
        ∀ q', A.IsLeastSquaresSol (WithLp.toLp 2 (-r)) (WithLp.toLp 2 q') →
          euclidNormSq (L *ᵥ q) ≤ euclidNormSq (L *ᵥ q')) := by rfl

@[simp, grind =]
theorem isNullSpaceMin_iff {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} {r : Fin m → ℝ} {q : Fin n → ℝ} :
    IsNullSpaceMin A L r q ↔
      (A.IsLeastSquaresSol (WithLp.toLp 2 (-r)) (WithLp.toLp 2 q) ∧
        ∀ q', A.IsLeastSquaresSol (WithLp.toLp 2 (-r)) (WithLp.toLp 2 q') →
          euclidNormSq (L *ᵥ q) ≤ euclidNormSq (L *ᵥ q')) := by rfl

/-- Normal-equation equivalence for `IsNullSpaceMin`. -/
theorem isNullSpaceMin_iff_normalEq {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (r : Fin m → ℝ) (q : Fin n → ℝ) :
    IsNullSpaceMin A L r q ↔
      ((Aᵀ * A) *ᵥ q = -(Aᵀ *ᵥ r) ∧
        ∀ q', (Aᵀ * A) *ᵥ q' = -(Aᵀ *ᵥ r) →
          euclidNormSq (L *ᵥ q) ≤ euclidNormSq (L *ᵥ q')) := by
  have hiff : ∀ x : Fin n → ℝ,
      A.IsLeastSquaresSol (WithLp.toLp 2 (-r)) (WithLp.toLp 2 x) ↔
        (Aᵀ * A) *ᵥ x = -(Aᵀ *ᵥ r) := fun x ↦ by
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_neg]
  rw [isNullSpaceMin_def, hiff q]
  exact and_congr Iff.rfl ⟨fun h q' hq' ↦ h q' ((hiff q').mpr hq'),
    fun h q' hq' ↦ h q' ((hiff q').mp hq')⟩

/-- Under disjoint kernels `ker A ∩ ker L = {0}`, `Matrix.stackRows A L` has full column rank
`n`. -/
theorem rank_stackRows_eq_of_ker_disjoint {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (hker : ∀ v, A *ᵥ v = 0 → L *ᵥ v = 0 → v = 0) :
    (Matrix.stackRows A L).rank = n := by
  have hinj : Function.Injective (Matrix.stackRows A L).mulVec := fun u v huv ↦ by
    have hzero : Matrix.stackRows A L *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hA : A *ᵥ (u - v) = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct, Matrix.stackRows_apply] using
        congrFun hzero (Fin.castAdd p i)
    have hL : L *ᵥ (u - v) = 0 := by
      ext j; simpa [Matrix.mulVec, dotProduct, Matrix.stackRows_apply,
        show ¬ m + j.1 < m from by omega] using congrFun hzero (Fin.natAdd m j)
    exact sub_eq_zero.mp (hker (u - v) hA hL)
  have hfin := (Matrix.stackRows A L).mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, Module.finrank_pi] at hfin
  simpa [Matrix.rank] using hfin

private lemma dotProduct_orthogonal_mulVec {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x y : Fin d → ℝ) :
    dotProduct (Uᵀ *ᵥ x) (Uᵀ *ᵥ y) = dotProduct x y := by
  have hUt : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, hUt, Matrix.one_mulVec]

private lemma euclidNormSq_orthogonal_mulVec {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (z : Fin d → ℝ) :
    euclidNormSq (Uᵀ *ᵥ z) = euclidNormSq z := by
  rw [euclidNormSq_eq_dotProduct, euclidNormSq_eq_dotProduct, dotProduct_orthogonal_mulVec hU]

private lemma padColsZero_gsvdSigmaB_mulVec {m n k r_g s_g : ℕ} (hk_le : k ≤ n)
    (hrsk : r_g + s_g ≤ k) (β_g : Fin s_g → ℝ) (y : Fin n → ℝ) (i : Fin m) :
    (Matrix.padColsZero hk_le (Matrix.gsvdSigmaB m k r_g s_g β_g) *ᵥ y) i =
      if hi : i.1 < r_g then
        y ⟨i.1, lt_of_lt_of_le hi (le_trans (Nat.le_add_right r_g s_g) (hrsk.trans hk_le))⟩
      else if his : i.1 < r_g + s_g then
        β_g ⟨i.1 - r_g, by omega⟩ * y ⟨i.1, lt_of_lt_of_le his (hrsk.trans hk_le)⟩
      else 0 := by
  rw [Matrix.mulVec, dotProduct]
  by_cases his : i.1 < r_g + s_g
  · let j₀ : Fin n := ⟨i.1, lt_of_lt_of_le his (hrsk.trans hk_le)⟩
    rw [Finset.sum_eq_single j₀]
    · have hj₀k : j₀.1 < k := lt_of_lt_of_le his hrsk
      by_cases hi : i.1 < r_g
      · simp [j₀, hj₀k, hi]
      · simp [j₀, hj₀k, hi, show r_g ≤ i.1 by omega, his]
    · intro j _ hj
      by_cases hjk : j.1 < k
      · simp [Matrix.padColsZero_apply, hjk, Matrix.gsvdSigmaB_apply,
          show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
      · simp [Matrix.padColsZero_apply, hjk]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  · have hi : ¬ i.1 < r_g := by omega
    simp only [hi, ↓reduceDIte, his]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjk : j.1 < k <;>
      simp [Matrix.padColsZero_apply, hjk, Matrix.gsvdSigmaB_apply, hi, his]

private lemma euclidNormSq_mulVec_gsvdSigmaC {p n r_g s_g : ℕ}
    {L : Matrix (Fin p) (Fin n) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {γ_g : Fin s_g → ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hnrp : n - r_g ≤ p)
    (hC_M : Vᵀ * L * M = Matrix.padColsZero le_rfl (Matrix.gsvdSigmaC p n r_g s_g γ_g))
    (y : Fin n → ℝ) :
    euclidNormSq (L *ᵥ (M *ᵥ y)) =
      ∑ j : Fin n, (if hjr : j.1 < r_g then 0
        else if hjs : j.1 < r_g + s_g then γ_g ⟨j.1 - r_g, by omega⟩ ^ 2 else 1) * y j ^ 2 := by
  rw [← euclidNormSq_orthogonal_mulVec hV (L *ᵥ (M *ᵥ y))]
  have hmul : Vᵀ *ᵥ (L *ᵥ (M *ᵥ y)) = Matrix.gsvdSigmaC p n r_g s_g γ_g *ᵥ y := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hC_M]
    ext i; simp [Matrix.mulVec, dotProduct]
  rw [hmul, euclidNormSq_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, Matrix.gsvdSigmaC_transpose_mul_self hnrp γ_g, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec_diagonal]; ring

/-- Given Paige–Saunders GSVD factors `U, V, M` of `(A, Lᵀ)` with `(stackRows A L).rank = n` and
positive `β_g`, the explicit GSVD spectral vector `q_gsvd = M *ᵥ y_gsvd` is the unique
`IsNullSpaceMin A L r` solution. -/
theorem isNullSpaceMin_of_paigeSaundersGSVD_equivM {m n p r_g s_g : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin p) (Fin n) ℝ) (r : Fin m → ℝ)
    {β_g γ_g : Fin s_g → ℝ} {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hM : IsUnit M) (hrsn : r_g + s_g ≤ n) (hrsm : r_g + s_g ≤ m) (hnrp : n - r_g ≤ p)
    (hβ_pos : ∀ i : Fin s_g, 0 < β_g i)
    (hB_M : Uᵀ * A * M = Matrix.padColsZero le_rfl (Matrix.gsvdSigmaB m n r_g s_g β_g))
    (hC_M : Vᵀ * L * M = Matrix.padColsZero le_rfl (Matrix.gsvdSigmaC p n r_g s_g γ_g)) :
    let u := Uᵀ *ᵥ r
    let y_gsvd : Fin n → ℝ := fun j ↦
      if hjr : j.1 < r_g then
        -u ⟨j.1, lt_of_lt_of_le hjr (le_trans (Nat.le_add_right r_g s_g) hrsm)⟩
      else if hjs : j.1 < r_g + s_g then
        -u ⟨j.1, lt_of_lt_of_le hjs hrsm⟩ / β_g ⟨j.1 - r_g, by omega⟩
      else 0
    let q_gsvd := M *ᵥ y_gsvd
    IsNullSpaceMin A L r q_gsvd ∧ ∀ q', IsNullSpaceMin A L r q' → q' = q_gsvd := by
  intro u y_gsvd q_gsvd
  obtain ⟨uM, huM⟩ := hM
  let Minv : Matrix (Fin n) (Fin n) ℝ := ↑uM⁻¹
  have hrepr : ∀ x : Fin n → ℝ, M *ᵥ (Minv *ᵥ x) = x := fun x ↦ by
    rw [Matrix.mulVec_mulVec, ← huM, uM.mul_inv, Matrix.one_mulVec]
  let termA : (Fin n → ℝ) → Fin m → ℝ := fun y i ↦
    if hi : i.1 < r_g then
      (y ⟨i.1, lt_of_lt_of_le hi (le_trans (Nat.le_add_right r_g s_g) hrsn)⟩ + u i) ^ 2
    else if his : i.1 < r_g + s_g then
      (β_g ⟨i.1 - r_g, by omega⟩ * y ⟨i.1, lt_of_lt_of_le his hrsn⟩ + u i) ^ 2
    else u i ^ 2
  have hres_eq : ∀ y : Fin n → ℝ, euclidNormSq (A *ᵥ (M *ᵥ y) + r) = ∑ i : Fin m, termA y i := by
    intro y
    rw [← euclidNormSq_orthogonal_mulVec hU (A *ᵥ (M *ᵥ y) + r), euclidNormSq_def,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB_M]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.add_apply, padColsZero_gsvdSigmaB_mulVec le_rfl hrsn β_g y i]
    dsimp [termA]; split_ifs <;> simp [u]
  have htermA_gsvd : ∀ i : Fin m, termA y_gsvd i = if r_g + s_g ≤ i.1 then u i ^ 2 else 0 := by
    intro i; dsimp [termA]
    by_cases hi : i.1 < r_g
    · simp [hi, show ¬ r_g + s_g ≤ i.1 by omega, y_gsvd]
    · by_cases his : i.1 < r_g + s_g
      · simp only [hi, ↓reduceDIte, his, show ¬ r_g + s_g ≤ i.1 by omega, ↓reduceIte, y_gsvd]
        rw [mul_div_cancel₀ _ (hβ_pos _).ne', neg_add_cancel, zero_pow two_ne_zero]
      · simp [hi, his, show r_g + s_g ≤ i.1 by omega]
  have htermA_le : ∀ (y : Fin n → ℝ) (i : Fin m), termA y_gsvd i ≤ termA y i := fun y i ↦ by
    rw [htermA_gsvd i]; dsimp [termA]
    split_ifs <;> first | omega | exact le_rfl | exact sq_nonneg _
  have hnorm_sq_eq : ∀ q : Fin n → ℝ,
      ‖A.toEuclideanLin (WithLp.toLp 2 q) - WithLp.toLp 2 (-r)‖ ^ 2 =
        euclidNormSq (A *ᵥ q + r) := fun q ↦ by
    rw [← euclidNormSq_eq_norm_sq_toLp]; congr 1; ext i; simp [Matrix.toLpLin_apply, sub_neg_eq_add]
  have hqg_ls : A.IsLeastSquaresSol (WithLp.toLp 2 (-r)) (WithLp.toLp 2 q_gsvd) := fun y ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖A.toEuclideanLin (WithLp.toLp 2 q_gsvd) - WithLp.toLp 2 (-r)‖ ^ 2 ≤
      ‖A.toEuclideanLin (WithLp.toLp 2 y.ofLp) - WithLp.toLp 2 (-r)‖ ^ 2
    rw [hnorm_sq_eq q_gsvd, hnorm_sq_eq y.ofLp]
    conv_rhs => rw [← hrepr y.ofLp, hres_eq]
    dsimp [q_gsvd]; rw [hres_eq y_gsvd]
    exact Finset.sum_le_sum fun i _ ↦ htermA_le (Minv *ᵥ y.ofLp) i
  have hls_coords : ∀ q' : Fin n → ℝ,
      A.IsLeastSquaresSol (WithLp.toLp 2 (-r)) (WithLp.toLp 2 q') →
      ∀ j : Fin n, j.1 < r_g + s_g → (Minv *ᵥ q') j = y_gsvd j := by
    intro q' hq' j hj
    let y' := Minv *ᵥ q'
    have hle : ∑ i : Fin m, termA y' i ≤ ∑ i : Fin m, termA y_gsvd i := by
      rw [← hres_eq y', hrepr q', ← hres_eq y_gsvd, ← hnorm_sq_eq q', ← hnorm_sq_eq q_gsvd]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mpr
        (hq' (WithLp.toLp 2 q_gsvd))
    let i₀ : Fin m := ⟨j.1, lt_of_lt_of_le hj hrsm⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hle
    have hrest := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ.erase i₀) ↦ htermA_le y' i
    have hi₀_le : termA y' i₀ ≤ termA y_gsvd i₀ := by linarith
    simp only [htermA_gsvd i₀, show ¬ r_g + s_g ≤ i₀.1 by dsimp [i₀]; omega, ↓reduceIte] at hi₀_le
    by_cases hjr : j.1 < r_g
    · dsimp [termA] at hi₀_le; simp only [i₀, hjr, ↓reduceDIte] at hi₀_le
      have hsq0 := sq_eq_zero_iff.mp (le_antisymm hi₀_le (sq_nonneg _))
      have hfin : (⟨j.1, lt_of_lt_of_le hjr (le_trans (Nat.le_add_right r_g s_g) hrsn)⟩ :
          Fin n) = j := Fin.ext rfl
      rw [hfin] at hsq0; change y' j = y_gsvd j; dsimp [y_gsvd]; simp only [hjr, ↓reduceDIte]
      linarith
    · dsimp [termA] at hi₀_le; simp only [i₀, hjr, hj, ↓reduceDIte] at hi₀_le
      have hsq0 := sq_eq_zero_iff.mp (le_antisymm hi₀_le (sq_nonneg _))
      have hfin : (⟨j.1, lt_of_lt_of_le hj hrsn⟩ : Fin n) = j := Fin.ext rfl
      rw [hfin] at hsq0; change y' j = y_gsvd j; dsimp [y_gsvd]; simp only [hjr, ↓reduceDIte, hj]
      exact eq_div_of_mul_eq (hβ_pos _).ne' (by linarith)
  let termL : (Fin n → ℝ) → Fin n → ℝ := fun y j ↦
    (if hjr : j.1 < r_g then 0
     else if hjs : j.1 < r_g + s_g then γ_g ⟨j.1 - r_g, by omega⟩ ^ 2 else 1) * y j ^ 2
  have hL_sq_eq : ∀ y : Fin n → ℝ, euclidNormSq (L *ᵥ (M *ᵥ y)) = ∑ j : Fin n, termL y j :=
    euclidNormSq_mulVec_gsvdSigmaC hV hnrp hC_M
  have htermL_le : ∀ (q' : Fin n → ℝ),
      A.IsLeastSquaresSol (WithLp.toLp 2 (-r)) (WithLp.toLp 2 q') →
      ∀ j : Fin n, termL y_gsvd j ≤ termL (Minv *ᵥ q') j := fun q' hq' j ↦ by
    dsimp [termL]
    by_cases hjr : j.1 < r_g
    · simp [hjr]
    · by_cases hjs : j.1 < r_g + s_g
      · rw [hls_coords q' hq' j hjs]
      · simp [hjr, hjs, y_gsvd, sq_nonneg]
  have hL_min : ∀ q' : Fin n → ℝ,
      A.IsLeastSquaresSol (WithLp.toLp 2 (-r)) (WithLp.toLp 2 q') →
      euclidNormSq (L *ᵥ q_gsvd) ≤ euclidNormSq (L *ᵥ q') := fun q' hq' ↦ by
    dsimp [q_gsvd]; rw [← hrepr q', hL_sq_eq y_gsvd, hL_sq_eq (Minv *ᵥ q')]
    exact Finset.sum_le_sum fun j _ ↦ htermL_le q' hq' j
  refine ⟨⟨hqg_ls, hL_min⟩, fun q' ⟨hq'_ls, hq'_min⟩ ↦ ?_⟩
  let y' := Minv *ᵥ q'
  have hy'_eq : y' = y_gsvd := by
    ext j
    by_cases hjs : j.1 < r_g + s_g
    · exact hls_coords q' hq'_ls j hjs
    · have hjr : ¬ j.1 < r_g := by omega
      have hle_L : ∑ k : Fin n, termL y' k ≤ ∑ k : Fin n, termL y_gsvd k := by
        rw [← hL_sq_eq y', hrepr q', ← hL_sq_eq y_gsvd]; exact hq'_min q_gsvd hqg_ls
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hle_L
      have hrest := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ.erase j) ↦ htermL_le q' hq'_ls k
      have hj_le : termL y' j ≤ termL y_gsvd j := by linarith
      dsimp [termL] at hj_le
      simp only [hjr, ↓reduceDIte, hjs, one_mul, y_gsvd, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at hj_le
      simp [hjr, hjs, y_gsvd, sq_eq_zero_iff.mp (le_antisymm hj_le (sq_nonneg _))]
  rw [← hrepr q']; change M *ᵥ y' = q_gsvd; rw [hy'_eq]

/-- Paige–Saunders GSVD representation of the unique constrained least-squares solution
`IsNullSpaceMin A L r` under `ker A ∩ ker L = {0}`. -/
theorem exists_isNullSpaceMin_paigeSaundersGSVD {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin p) (Fin n) ℝ) (r : Fin m → ℝ)
    (hker : ∀ v, A *ᵥ v = 0 → L *ᵥ v = 0 → v = 0) :
    (Matrix.stackRows A L).rank = n ∧
    ∃ (r_g s_g : ℕ) (β_g γ_g : Fin s_g → ℝ)
      (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
      (M : Matrix (Fin n) (Fin n) ℝ) (hrsm : r_g + s_g ≤ m),
      U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧
      IsUnit M ∧ r_g + s_g ≤ n ∧ n - r_g ≤ p ∧
      (∀ i : Fin s_g, 0 < β_g i ∧ β_g i < 1 ∧ 0 < γ_g i ∧ γ_g i < 1 ∧
        β_g i ^ 2 + γ_g i ^ 2 = 1) ∧
      Antitone β_g ∧ Monotone γ_g ∧
      Uᵀ * A * M = Matrix.padColsZero le_rfl (Matrix.gsvdSigmaB m n r_g s_g β_g) ∧
      Vᵀ * L * M = Matrix.padColsZero le_rfl (Matrix.gsvdSigmaC p n r_g s_g γ_g) ∧
      IsNullSpaceMin A L r
        (M *ᵥ fun j ↦
          if hjr : j.1 < r_g then
            -(Uᵀ *ᵥ r) ⟨j.1, lt_of_lt_of_le hjr (le_trans (Nat.le_add_right r_g s_g) hrsm)⟩
          else if hjs : j.1 < r_g + s_g then
            -(Uᵀ *ᵥ r) ⟨j.1, lt_of_lt_of_le hjs hrsm⟩ / β_g ⟨j.1 - r_g, by omega⟩
          else 0) := by
  have hrank : (Matrix.stackRows A L).rank = n := rank_stackRows_eq_of_ker_disjoint A L hker
  refine ⟨hrank, ?_⟩
  obtain ⟨hk_le_n, r_g, s_g, β_g, γ_g, U, V, M, hU, hV, hM, hrsk, hrsm, hkrp, hbg, hβ, hγ,
    hB_M, hC_M⟩ := Matrix.exists_paigeSaundersGSVD_equivM A Lᵀ
  have hk : (Matrix.stackRows A (Lᵀ)ᵀ).rank = n := by rwa [Matrix.transpose_transpose]
  generalize hk_eq : (Matrix.stackRows A (Lᵀ)ᵀ).rank = k at hk hk_le_n hrsk hkrp hB_M hC_M
  subst hk; rw [Matrix.transpose_transpose] at hC_M
  exact ⟨r_g, s_g, β_g, γ_g, U, V, M, hrsm, hU, hV, hM, hrsk, hkrp, hbg, hβ, hγ, hB_M, hC_M,
    (isNullSpaceMin_of_paigeSaundersGSVD_equivM A L r hU hV hM hrsk hrsm hkrp
      (fun i ↦ (hbg i).1) hB_M hC_M).1⟩

/-- Under disjoint kernels `ker A ∩ ker L = {0}`, `IsNullSpaceMin A L r` admits a unique
solution. -/
theorem existsUnique_isNullSpaceMin_of_ker_disjoint {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin p) (Fin n) ℝ) (r : Fin m → ℝ)
    (hker : ∀ v, A *ᵥ v = 0 → L *ᵥ v = 0 → v = 0) :
    ∃! q : Fin n → ℝ, IsNullSpaceMin A L r q := by
  obtain ⟨_, r_g, s_g, β_g, γ_g, U, V, M, hrsm, hU, hV, hM, hrsn, hnrp, hbg, _, _,
    hB_M, hC_M, _⟩ := exists_isNullSpaceMin_paigeSaundersGSVD A L r hker
  have hmain := isNullSpaceMin_of_paigeSaundersGSVD_equivM A L r hU hV hM hrsn hrsm hnrp
    (fun i ↦ (hbg i).1) hB_M hC_M
  exact ⟨_, hmain.1, hmain.2⟩

end ConstrainedLeastSquaresGSVD

/-! ### Section 2: Repaired truncated Paige–Saunders GSVD step and spectral filtering -/

section TruncatedPaigeSaundersGSVD

/-- Truncated Paige–Saunders GSVD spectral coordinate vector parameterized by retained
generalized singular component count `ℓ : ℕ`: retains all `r_g` unregularized components in
`ker L` (`j < r_g`) together with the `min ℓ s_g` largest generalized singular components
`r_g ≤ j < r_g + min ℓ s_g` under Paige–Saunders `Antitone β_g` (`Monotone γ_g`) ordering. -/
def paigeSaundersTGSVDCoord {m n r_g s_g : ℕ} (hrsm : r_g + s_g ≤ m)
    (U : Matrix (Fin m) (Fin m) ℝ) (β_g : Fin s_g → ℝ) (r : Fin m → ℝ)
    (ℓ : ℕ) (j : Fin n) : ℝ :=
  if hjr : j.1 < r_g then
    -(Uᵀ *ᵥ r) ⟨j.1, lt_of_lt_of_le hjr (le_trans (Nat.le_add_right r_g s_g) hrsm)⟩
  else if hjl : j.1 < r_g + min ℓ s_g then
    -(Uᵀ *ᵥ r) ⟨j.1, lt_of_lt_of_le hjl
      ((Nat.add_le_add_left (min_le_right ℓ s_g) r_g).trans hrsm)⟩ /
      β_g ⟨j.1 - r_g, by omega⟩
  else 0

/-- Definitional unfolding of `paigeSaundersTGSVDCoord`. -/
theorem paigeSaundersTGSVDCoord_def {m n r_g s_g : ℕ} (hrsm : r_g + s_g ≤ m)
    (U : Matrix (Fin m) (Fin m) ℝ) (β_g : Fin s_g → ℝ) (r : Fin m → ℝ) (ℓ : ℕ) :
    paigeSaundersTGSVDCoord hrsm U β_g r ℓ = fun j : Fin n ↦
      if hjr : j.1 < r_g then
        -(Uᵀ *ᵥ r) ⟨j.1, lt_of_lt_of_le hjr (le_trans (Nat.le_add_right r_g s_g) hrsm)⟩
      else if hjl : j.1 < r_g + min ℓ s_g then
        -(Uᵀ *ᵥ r) ⟨j.1, lt_of_lt_of_le hjl
          ((Nat.add_le_add_left (min_le_right ℓ s_g) r_g).trans hrsm)⟩ /
          β_g ⟨j.1 - r_g, by omega⟩
      else 0 := by rfl

@[simp, grind =]
theorem paigeSaundersTGSVDCoord_apply {m n r_g s_g : ℕ} (hrsm : r_g + s_g ≤ m)
    (U : Matrix (Fin m) (Fin m) ℝ) (β_g : Fin s_g → ℝ) (r : Fin m → ℝ)
    (ℓ : ℕ) (j : Fin n) :
    paigeSaundersTGSVDCoord hrsm U β_g r ℓ j =
      if hjr : j.1 < r_g then
        -(Uᵀ *ᵥ r) ⟨j.1, lt_of_lt_of_le hjr (le_trans (Nat.le_add_right r_g s_g) hrsm)⟩
      else if hjl : j.1 < r_g + min ℓ s_g then
        -(Uᵀ *ᵥ r) ⟨j.1, lt_of_lt_of_le hjl
          ((Nat.add_le_add_left (min_le_right ℓ s_g) r_g).trans hrsm)⟩ /
          β_g ⟨j.1 - r_g, by omega⟩
      else 0 := by rfl

/-- Repaired truncated Paige–Saunders GSVD step `q_ℓ = M *ᵥ paigeSaundersTGSVDCoord ... ℓ` in
`ℝ^n` retaining `r_g` null-space components of `L` and `min ℓ s_g` generalized singular
components. -/
def paigeSaundersTGSVDStep {m n r_g s_g : ℕ} (hrsm : r_g + s_g ≤ m)
    (U : Matrix (Fin m) (Fin m) ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (β_g : Fin s_g → ℝ) (r : Fin m → ℝ) (ℓ : ℕ) : Fin n → ℝ :=
  M *ᵥ paigeSaundersTGSVDCoord hrsm U β_g r ℓ

/-- Definitional unfolding of `paigeSaundersTGSVDStep`. -/
theorem paigeSaundersTGSVDStep_def {m n r_g s_g : ℕ} (hrsm : r_g + s_g ≤ m)
    (U : Matrix (Fin m) (Fin m) ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (β_g : Fin s_g → ℝ) (r : Fin m → ℝ) (ℓ : ℕ) :
    paigeSaundersTGSVDStep hrsm U M β_g r ℓ =
      M *ᵥ paigeSaundersTGSVDCoord hrsm U β_g r ℓ := by rfl

@[simp, grind =]
theorem paigeSaundersTGSVDStep_apply {m n r_g s_g : ℕ} (hrsm : r_g + s_g ≤ m)
    (U : Matrix (Fin m) (Fin m) ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (β_g : Fin s_g → ℝ) (r : Fin m → ℝ) (ℓ : ℕ) (i : Fin n) :
    paigeSaundersTGSVDStep hrsm U M β_g r ℓ i =
      (M *ᵥ paigeSaundersTGSVDCoord hrsm U β_g r ℓ) i := by rfl

/-- Column-expansion representation of `paigeSaundersTGSVDStep` as a linear combination of the
columns `z_j = realMatCol M j` of the invertible right GSVD factor `M`. -/
theorem paigeSaundersTGSVDStep_eq_sum_cols {m n r_g s_g : ℕ} (hrsm : r_g + s_g ≤ m)
    (U : Matrix (Fin m) (Fin m) ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (β_g : Fin s_g → ℝ) (r : Fin m → ℝ) (ℓ : ℕ) :
    paigeSaundersTGSVDStep hrsm U M β_g r ℓ =
      ∑ j : Fin n, paigeSaundersTGSVDCoord hrsm U β_g r ℓ j • realMatCol M j := by
  ext i
  rw [paigeSaundersTGSVDStep_apply, Matrix.mulVec, dotProduct, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

/-- When `s_g ≤ ℓ`, `paigeSaundersTGSVDCoord` coincides with the untruncated Paige–Saunders GSVD
spectral coordinate vector. -/
theorem paigeSaundersTGSVDCoord_of_le {m n r_g s_g : ℕ} (hrsm : r_g + s_g ≤ m)
    (U : Matrix (Fin m) (Fin m) ℝ) (β_g : Fin s_g → ℝ) (r : Fin m → ℝ)
    {ℓ : ℕ} (hℓ : s_g ≤ ℓ) (j : Fin n) :
    paigeSaundersTGSVDCoord hrsm U β_g r ℓ j =
      if hjr : j.1 < r_g then
        -(Uᵀ *ᵥ r) ⟨j.1, lt_of_lt_of_le hjr (le_trans (Nat.le_add_right r_g s_g) hrsm)⟩
      else if hjs : j.1 < r_g + s_g then
        -(Uᵀ *ᵥ r) ⟨j.1, lt_of_lt_of_le hjs hrsm⟩ / β_g ⟨j.1 - r_g, by omega⟩
      else 0 := by
  rw [paigeSaundersTGSVDCoord_apply]
  by_cases hjr : j.1 < r_g
  · simp [hjr]
  · have hmin : min ℓ s_g = s_g := min_eq_right hℓ
    by_cases hjs : j.1 < r_g + s_g
    · simp [hjr, hjs, show j.1 < r_g + min ℓ s_g by omega]
    · simp [hjr, hjs, show ¬ j.1 < r_g + min ℓ s_g by omega]

/-- **Full-rank reduction**: whenever `s_g ≤ ℓ` (in particular at `ℓ = s_g`), the truncated
Paige–Saunders GSVD step `paigeSaundersTGSVDStep hrsm U M β_g r ℓ` equals the untruncated GSVD
solution and uniquely satisfies `IsNullSpaceMin A L r`. -/
theorem isNullSpaceMin_paigeSaundersTGSVDStep_full {m n p r_g s_g : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin p) (Fin n) ℝ) (r : Fin m → ℝ)
    {β_g γ_g : Fin s_g → ℝ} {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hM : IsUnit M) (hrsn : r_g + s_g ≤ n) (hrsm : r_g + s_g ≤ m) (hnrp : n - r_g ≤ p)
    (hβ_pos : ∀ i : Fin s_g, 0 < β_g i)
    (hB_M : Uᵀ * A * M = Matrix.padColsZero le_rfl (Matrix.gsvdSigmaB m n r_g s_g β_g))
    (hC_M : Vᵀ * L * M = Matrix.padColsZero le_rfl (Matrix.gsvdSigmaC p n r_g s_g γ_g))
    {ℓ : ℕ} (hℓ : s_g ≤ ℓ) :
    IsNullSpaceMin A L r (paigeSaundersTGSVDStep hrsm U M β_g r ℓ) ∧
      ∀ q', IsNullSpaceMin A L r q' → q' = paigeSaundersTGSVDStep hrsm U M β_g r ℓ := by
  have hstep : paigeSaundersTGSVDStep hrsm U M β_g r ℓ =
      M *ᵥ fun j ↦
        if hjr : j.1 < r_g then
          -(Uᵀ *ᵥ r) ⟨j.1, lt_of_lt_of_le hjr (le_trans (Nat.le_add_right r_g s_g) hrsm)⟩
        else if hjs : j.1 < r_g + s_g then
          -(Uᵀ *ᵥ r) ⟨j.1, lt_of_lt_of_le hjs hrsm⟩ / β_g ⟨j.1 - r_g, by omega⟩
        else 0 := by
    rw [paigeSaundersTGSVDStep_def]
    exact congrArg (M *ᵥ ·) (funext fun j ↦ paigeSaundersTGSVDCoord_of_le hrsm U β_g r hℓ j)
  rw [hstep]
  exact isNullSpaceMin_of_paigeSaundersGSVD_equivM A L r hU hV hM hrsn hrsm hnrp hβ_pos hB_M hC_M

/-- **Seminorm filtering monotonicity**: increasing the truncation parameter `ℓ₁ ≤ ℓ₂`
monotonically increases the regularization seminorm `euclidNormSq (L *ᵥ q_ℓ)`. -/
theorem euclidNormSq_mulVec_paigeSaundersTGSVDStep_mono {m n p r_g s_g : ℕ}
    {L : Matrix (Fin p) (Fin n) ℝ} {β_g γ_g : Fin s_g → ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin p) (Fin p) ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hrsm : r_g + s_g ≤ m) (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hnrp : n - r_g ≤ p)
    (hC_M : Vᵀ * L * M = Matrix.padColsZero le_rfl (Matrix.gsvdSigmaC p n r_g s_g γ_g))
    (r : Fin m → ℝ) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    euclidNormSq (L *ᵥ paigeSaundersTGSVDStep hrsm U M β_g r ℓ₁) ≤
      euclidNormSq (L *ᵥ paigeSaundersTGSVDStep hrsm U M β_g r ℓ₂) := by
  rw [paigeSaundersTGSVDStep_def, paigeSaundersTGSVDStep_def,
    euclidNormSq_mulVec_gsvdSigmaC hV hnrp hC_M, euclidNormSq_mulVec_gsvdSigmaC hV hnrp hC_M]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> positivity)
  rw [paigeSaundersTGSVDCoord_apply, paigeSaundersTGSVDCoord_apply]
  by_cases hjr : j.1 < r_g
  · simp [hjr]
  · by_cases hjl1 : j.1 < r_g + min ℓ₁ s_g
    · simp [hjr, hjl1,
        lt_of_lt_of_le hjl1 (Nat.add_le_add_left (min_le_min_right s_g hℓ) r_g)]
    · simp only [hjr, ↓reduceDIte, hjl1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sq_nonneg _

/-- **Exact orthogonal-projection descent identity**: for every truncation count `ℓ : ℕ`, the
predicted step image `A *ᵥ q_ℓ` is an orthogonal projection of `-r` onto the retained left
generalized singular subspace, so `euclidNormSq (A *ᵥ q_ℓ) = -dotProduct (A *ᵥ q_ℓ) r`. -/
theorem euclidNormSq_mulVec_paigeSaundersTGSVDStep_eq_neg_dotProduct {m n r_g s_g : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin m) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {β_g : Fin s_g → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hrsn : r_g + s_g ≤ n) (hrsm : r_g + s_g ≤ m)
    (hβ_pos : ∀ i : Fin s_g, 0 < β_g i)
    (hB_M : Uᵀ * A * M = Matrix.padColsZero le_rfl (Matrix.gsvdSigmaB m n r_g s_g β_g))
    (r : Fin m → ℝ) (ℓ : ℕ) :
    euclidNormSq (A *ᵥ paigeSaundersTGSVDStep hrsm U M β_g r ℓ) =
      -dotProduct (A *ᵥ paigeSaundersTGSVDStep hrsm U M β_g r ℓ) r := by
  let y : Fin n → ℝ := paigeSaundersTGSVDCoord hrsm U β_g r ℓ
  let u := Uᵀ *ᵥ r
  let w := Uᵀ *ᵥ (A *ᵥ (M *ᵥ y))
  rw [paigeSaundersTGSVDStep_def, ← euclidNormSq_orthogonal_mulVec hU,
    ← dotProduct_orthogonal_mulVec hU]
  change euclidNormSq w = -dotProduct w u
  have hw_eq : w = Matrix.padColsZero le_rfl (Matrix.gsvdSigmaB m n r_g s_g β_g) *ᵥ y := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB_M]
  have hcoord : ∀ i : Fin m, w i = -u i ∨ w i = 0 := fun i ↦ by
    rw [hw_eq, padColsZero_gsvdSigmaB_mulVec le_rfl hrsn β_g y i]
    by_cases hi : i.1 < r_g
    · left; simp [hi, y, u]
    · by_cases his : i.1 < r_g + s_g
      · simp only [hi, ↓reduceDIte, his, y, paigeSaundersTGSVDCoord_apply]
        by_cases hil : i.1 < r_g + min ℓ s_g
        · left
          have hjl : (⟨i.1, lt_of_lt_of_le his hrsn⟩ : Fin n).1 < r_g + min ℓ s_g := hil
          simp only [↓reduceDIte, hjl]
          exact mul_div_cancel₀ _ (hβ_pos ⟨i.1 - r_g, by omega⟩).ne'
        · right
          have hjl : ¬ (⟨i.1, lt_of_lt_of_le his hrsn⟩ : Fin n).1 < r_g + min ℓ s_g := hil
          simp [hjl]
      · right; simp [hi, his]
  rw [euclidNormSq_def, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hcoord i with hwi | hwi <;> rw [hwi] <;> ring

/-- **Automatic kernel disjointness and Paige–Saunders GSVD existence for `Ĵ(σ)`**: for any
`0 < β`, `σ : Fin cfg.n → ℝ`, and regularization matrix `L : Matrix (Fin p) (Fin cfg.n) ℝ`,
`ker Ĵ(σ) = {0}` holds automatically, yielding `(stackRows (augmentedJacobianFin cfg β σ) L).rank
= cfg.n` and Paige–Saunders GSVD factors `(r_g, s_g, β_g, γ_g, U, V, M, hrsm)` with full active
column count `r_g + s_g = cfg.n`. -/
theorem exists_paigeSaundersTGSVD_augmentedJacobian (cfg : FDEMDevice) {p : ℕ}
    {β : ℝ} (hβ : 0 < β) (σ : Fin cfg.n → ℝ) (L : Matrix (Fin p) (Fin cfg.n) ℝ) :
    (∀ v, augmentedJacobian cfg β σ *ᵥ v = 0 → L *ᵥ v = 0 → v = 0) ∧
    (Matrix.stackRows (augmentedJacobianFin cfg β σ) L).rank = cfg.n ∧
    ∃ (r_g s_g : ℕ) (β_g γ_g : Fin s_g → ℝ)
      (U : Matrix (Fin (augmentedRowDim cfg)) (Fin (augmentedRowDim cfg)) ℝ)
      (V : Matrix (Fin p) (Fin p) ℝ) (M : Matrix (Fin cfg.n) (Fin cfg.n) ℝ)
      (hrsm : r_g + s_g ≤ augmentedRowDim cfg),
      U ∈ Matrix.orthogonalGroup (Fin (augmentedRowDim cfg)) ℝ ∧
      V ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧ IsUnit M ∧
      r_g + s_g = cfg.n ∧ cfg.n - r_g ≤ p ∧
      (∀ i : Fin s_g, 0 < β_g i ∧ β_g i < 1 ∧ 0 < γ_g i ∧ γ_g i < 1 ∧
        β_g i ^ 2 + γ_g i ^ 2 = 1) ∧
      Antitone β_g ∧ Monotone γ_g ∧
      Uᵀ * augmentedJacobianFin cfg β σ * M =
        Matrix.padColsZero le_rfl
          (Matrix.gsvdSigmaB (augmentedRowDim cfg) cfg.n r_g s_g β_g) ∧
      Vᵀ * L * M = Matrix.padColsZero le_rfl (Matrix.gsvdSigmaC p cfg.n r_g s_g γ_g) ∧
      (∀ r : Fin (augmentedRowDim cfg) → ℝ,
        IsNullSpaceMin (augmentedJacobianFin cfg β σ) L r
          (paigeSaundersTGSVDStep hrsm U M β_g r s_g)) := by
  have hker_aug : ∀ v, augmentedJacobian cfg β σ *ᵥ v = 0 → v = 0 := fun v hv ↦ by
    have h0 : ((augmentedJacobian cfg β σ)ᵀ * augmentedJacobian cfg β σ) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    exact Matrix.mulVec_injective_of_isUnit
      (isUnit_augmentedJacobian_transpose_mul_self cfg hβ σ) (by simpa using h0)
  have hker_fin : ∀ v, augmentedJacobianFin cfg β σ *ᵥ v = 0 → v = 0 := fun v hv ↦
    hker_aug v (funext fun q_idx ↦ by
      simpa only [augmentedJacobianFin_mulVec_apply, Equiv.apply_symm_apply, Pi.zero_apply] using
        congrFun hv ((augmentedRowEquiv cfg).symm q_idx))
  obtain ⟨hrank, r_g, s_g, β_g, γ_g, U, V, M, hrsm, hU, hV, hM, hrsn, hnrp, hbg,
    hβ_anti, hγ_mono, hB_M, hC_M, _⟩ :=
    exists_isNullSpaceMin_paigeSaundersGSVD (augmentedJacobianFin cfg β σ) L 0
      (fun v hv _ ↦ hker_fin v hv)
  have hrs_eq : r_g + s_g = cfg.n := by
    by_contra hne
    let j₀ : Fin cfg.n := ⟨r_g + s_g, Nat.lt_of_le_of_ne hrsn hne⟩
    let e : Fin cfg.n → ℝ := Pi.single j₀ 1
    have hUt0 : Uᵀ *ᵥ (augmentedJacobianFin cfg β σ *ᵥ (M *ᵥ e)) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB_M]
      ext i; rw [padColsZero_gsvdSigmaB_mulVec le_rfl hrsn β_g e i, Pi.zero_apply]
      by_cases hi : i.1 < r_g
      · have hij : (⟨i.1, lt_of_lt_of_le hi (le_trans (Nat.le_add_right r_g s_g) hrsn)⟩ :
            Fin cfg.n) ≠ j₀ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₀] at hv; omega
        simp [hi, e, Pi.single_eq_of_ne hij]
      · by_cases his : i.1 < r_g + s_g
        · have hij : (⟨i.1, lt_of_lt_of_le his hrsn⟩ : Fin cfg.n) ≠ j₀ := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp [j₀] at hv; omega
          simp [hi, his, e, Pi.single_eq_of_ne hij]
        · simp [hi, his]
    have hnorm0 : euclidNormSq (augmentedJacobianFin cfg β σ *ᵥ (M *ᵥ e)) = 0 := by
      rw [← euclidNormSq_orthogonal_mulVec hU, hUt0, euclidNormSq_zero]
    have he0 : e = 0 := Matrix.mulVec_injective_of_isUnit hM
      (by simpa using hker_fin (M *ᵥ e) (euclidNormSq_eq_zero_iff.mp hnorm0))
    simpa [e, j₀] using congrFun he0 j₀
  exact ⟨fun v hv _ ↦ hker_aug v hv, hrank, r_g, s_g, β_g, γ_g, U, V, M, hrsm,
    hU, hV, hM, hrs_eq, hnrp, hbg, hβ_anti, hγ_mono, hB_M, hC_M, fun r ↦
      (isNullSpaceMin_paigeSaundersTGSVDStep_full (augmentedJacobianFin cfg β σ) L r
        hU hV hM hrsn hrsm hnrp (fun i ↦ (hbg i).1) hB_M hC_M le_rfl).1⟩

end TruncatedPaigeSaundersGSVD

/-! ### Section 3: Erratum 2 — TGSVD dimension and signed index-range disproofs -/

section Erratum2TGSVD

/-- Dimension mismatch disproof: `2 * n ≠ n` for any `0 < n`, refuting the ambient dimension
`2n` assigned to `L̂ ∈ ℝ^{p × 2n}` and `S ⊆ ℝ^{2n}` for conductivity steps `q ∈ ℝ^n`. -/
theorem erratum_tgsvd_dimension_mismatch {n : ℕ} (hn : 0 < n) : 2 * n ≠ n := by omega

/-- Signed-integer empty-range disproof: for all integers `p ≤ n` and `κ ≤ n`, the TGSVD
truncation index bound `1 ≤ ℓ ∧ ℓ ≤ κ + p - 2 * n` is unsatisfiable over `ℤ`. -/
theorem erratum_tgsvd_index_range_empty {n p κ ℓ : ℤ} (hp : p ≤ n) (hκ : κ ≤ n) :
    ¬ (1 ≤ ℓ ∧ ℓ ≤ κ + p - 2 * n) := by omega

/-- Concrete `n = 2, p = 2, κ = 2` witness over signed integer indices `ℤ`: the true
`IsNullSpaceMin A L r` solution is uniquely `![1, 0] ≠ 0`, whereas the integer interval
`Finset.Icc (1 : ℤ) ((2 : ℤ) + 2 - 2 * 2)` is empty and any sum over it evaluates to
`0 ≠ ![1, 0]`. -/
theorem erratum_tgsvd_empty_sum_vs_true_min :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then -1 else 1) else (if j = 1 then 1 else 0)
    let r : Fin 2 → ℝ := ![-1, 0]
    (∀ v, A *ᵥ v = 0 → L *ᵥ v = 0 → v = 0) ∧
    (IsNullSpaceMin A L r ![1, 0] ∧ ∀ q', IsNullSpaceMin A L r q' → q' = ![1, 0]) ∧
    (![(1 : ℝ), 0] ≠ 0) ∧
    Finset.Icc (1 : ℤ) ((2 : ℤ) + 2 - 2 * 2) = ∅ ∧
    (∀ f : ℤ → Fin 2 → ℝ, ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((2 : ℤ) + 2 - 2 * 2), f ℓ = 0) ∧
    (0 : Fin 2 → ℝ) ≠ ![1, 0] := by
  intro A L r
  have hker : ∀ v, A *ᵥ v = 0 → L *ᵥ v = 0 → v = 0 := fun v hv _ ↦ by simpa [A] using hv
  have hres0 : A.toEuclideanLin (WithLp.toLp 2 ![1, 0]) - WithLp.toLp 2 (-r) = 0 := by
    ext i; fin_cases i <;> simp [A, r]
  have hls : A.IsLeastSquaresSol (WithLp.toLp 2 (-r)) (WithLp.toLp 2 ![1, 0]) :=
    Matrix.isLeastSquaresSol_of_toEuclideanLin_eq (sub_eq_zero.mp hres0)
  have hls_uniq : ∀ q', A.IsLeastSquaresSol (WithLp.toLp 2 (-r)) (WithLp.toLp 2 q') →
      q' = ![1, 0] := fun q' hq' ↦ by
    have h0 := hq' (WithLp.toLp 2 ![1, 0]); rw [hres0, norm_zero] at h0
    have hzero := norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hzero
    fin_cases i <;> simpa [A, r, Matrix.toLpLin_apply, sub_eq_zero] using hi
  have hmin : IsNullSpaceMin A L r ![1, 0] := ⟨hls, fun q' hq' ↦ by rw [hls_uniq q' hq']⟩
  have hne : ![(1 : ℝ), 0] ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hemp : Finset.Icc (1 : ℤ) ((2 : ℤ) + 2 - 2 * 2) = ∅ := by decide
  exact ⟨hker, ⟨hmin, fun q' ⟨hq', _⟩ ↦ hls_uniq q' hq'⟩, hne, hemp,
    fun f ↦ by rw [hemp, Finset.sum_empty], hne.symm⟩

end Erratum2TGSVD

/-! ### Section 4: Armijo–Goldstein damped step on the open positive orthant -/

section ArmijoGoldstein

/-- **Armijo–Goldstein line-search existence on the open positive orthant**: whenever
`σ ∈ colConePos cfg.n`, `0 < euclidNormSq (Ĵ(σ) *ᵥ q)`, and `q` satisfies the descent bound
`c * euclidNormSq (Ĵ(σ) *ᵥ q) ≤ -dotProduct (Ĵ(σ) *ᵥ q) r̂(σ)` with `1 / 4 < c`, there exists
`α > 0` such that every step `α' ∈ (0, α]` keeps `σ + α' • q ∈ colConePos cfg.n` and satisfies
the Armijo–Goldstein sufficient-decrease inequality. -/
theorem exists_armijo_pos_step_colConePos
    (cfg : FDEMDevice) {σ : Fin cfg.n → ℝ} (hσ : σ ∈ colConePos cfg.n)
    (bδ : MeasIdx cfg → ℂ) (ξ q : Fin cfg.n → ℝ) {β c : ℝ} (hc : 1 / 4 < c)
    (hq_nz : 0 < euclidNormSq (augmentedJacobian cfg β σ *ᵥ q))
    (hdesc : c * euclidNormSq (augmentedJacobian cfg β σ *ᵥ q) ≤
      -dotProduct (augmentedJacobian cfg β σ *ᵥ q) (augmentedResidual cfg bδ ξ β σ)) :
    ∃ α > 0, ∀ α' ∈ Set.Ioc 0 α,
      σ + α' • q ∈ colConePos cfg.n ∧
      euclidNormSq (augmentedResidual cfg bδ ξ β σ) -
        euclidNormSq (augmentedResidual cfg bδ ξ β (σ + α' • q)) ≥
      (1 / 2 : ℝ) * α' * euclidNormSq (augmentedJacobian cfg β σ *ᵥ q) := by
  have hopen : IsOpen ((fun t : ℝ ↦ σ + t • q) ⁻¹' colConePos cfg.n) :=
    (isOpen_colConePos cfg.n).preimage
      (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.isOpen_iff.mp hopen 0 (by simpa using hσ)
  let g : ℝ → ℝ := fun t ↦ euclidNormSq (augmentedResidual cfg bδ ξ β (σ + t • q))
  have hline_deriv : HasDerivAt (fun t : ℝ ↦ σ + t • q) q (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add σ
  have hhalf := hasFDerivAt_half_euclidNormSq_augmentedResidual_of_pos cfg bδ ξ β hσ
  let d₀ : ℝ := 2 * dotProduct (augmentedJacobian cfg β σ *ᵥ q) (augmentedResidual cfg bδ ξ β σ)
  have hg_deriv : HasDerivAt g d₀ (0 : ℝ) := by
    have hcomp := (hhalf.comp_hasDerivAt_of_eq (0 : ℝ) hline_deriv (by simp)).const_mul (2 : ℝ)
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · dsimp [g]; ring
    · simp only [d₀, LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply]
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  have hstrict : d₀ < -(1 / 2 : ℝ) * euclidNormSq (augmentedJacobian cfg β σ *ᵥ q) := by
    dsimp [d₀]; linarith [mul_lt_mul_of_pos_right hc hq_nz]
  have hev := hg_deriv.tendsto_slope_zero_right.eventually (Iio_mem_nhds hstrict)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hev
  refine ⟨min (δ₁ / 2) (δ₂ / 2), lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos),
    fun α' ⟨hα'_pos, hα'_le⟩ ↦ ?_⟩
  have hα'_lt1 : α' < δ₁ := lt_of_le_of_lt (hα'_le.trans (min_le_left _ _)) (half_lt_self hδ₁_pos)
  have hα'_lt2 : α' < δ₂ := lt_of_le_of_lt (hα'_le.trans (min_le_right _ _)) (half_lt_self hδ₂_pos)
  refine ⟨hδ₁ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hα'_pos]; exact hα'_lt1),
    ?_⟩
  have hsl := hδ₂ (by rw [Real.dist_eq, sub_zero, abs_of_pos hα'_pos]; exact hα'_lt2) hα'_pos
  rw [zero_add, smul_eq_mul, inv_mul_eq_div, div_lt_iff₀ hα'_pos] at hsl
  dsimp only [g] at hsl; rw [zero_smul, add_zero] at hsl; linarith

/-- Specialization of `exists_armijo_pos_step_colConePos` to the exact normal-equation
Gauss–Newton direction: when `0 < β`, `σ ∈ colConePos cfg.n`, `q ≠ 0`, and
`(Ĵᵀ * Ĵ) *ᵥ q = -(Ĵᵀ *ᵥ r̂)`, every small step `α' ∈ (0, α]` remains in `colConePos cfg.n`
and satisfies the Armijo–Goldstein sufficient-decrease inequality. -/
theorem exists_armijo_pos_step_normalEq
    (cfg : FDEMDevice) {σ : Fin cfg.n → ℝ} (hσ : σ ∈ colConePos cfg.n)
    (bδ : MeasIdx cfg → ℂ) (ξ q : Fin cfg.n → ℝ) {β : ℝ} (hβ : 0 < β) (hq_ne : q ≠ 0)
    (hnorm : ((augmentedJacobian cfg β σ)ᵀ * augmentedJacobian cfg β σ) *ᵥ q =
      -((augmentedJacobian cfg β σ)ᵀ *ᵥ augmentedResidual cfg bδ ξ β σ)) :
    ∃ α > 0, ∀ α' ∈ Set.Ioc 0 α,
      σ + α' • q ∈ colConePos cfg.n ∧
      euclidNormSq (augmentedResidual cfg bδ ξ β σ) -
        euclidNormSq (augmentedResidual cfg bδ ξ β (σ + α' • q)) ≥
      (1 / 2 : ℝ) * α' * euclidNormSq (augmentedJacobian cfg β σ *ᵥ q) := by
  have hJq_nz : 0 < euclidNormSq (augmentedJacobian cfg β σ *ᵥ q) := by
    rw [euclidNormSq_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, dotProduct_comm]
    simpa only [star_trivial] using
      (posDef_augmentedJacobian_transpose_mul_self cfg hβ σ).dotProduct_mulVec_pos hq_ne
  have hdesc : (1 : ℝ) * euclidNormSq (augmentedJacobian cfg β σ *ᵥ q) ≤
      -dotProduct (augmentedJacobian cfg β σ *ᵥ q) (augmentedResidual cfg bδ ξ β σ) := by
    have hdot := congrArg (dotProduct q) hnorm
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      ← euclidNormSq_eq_dotProduct, dotProduct_neg, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose] at hdot
    linarith
  exact exists_armijo_pos_step_colConePos cfg hσ bδ ξ q (by norm_num) hJq_nz hdesc

/-- **Armijo–Goldstein step existence for EVERY truncated Paige–Saunders GSVD step**: for any
`σ ∈ colConePos cfg.n`, `0 < β`, any Paige–Saunders GSVD of `(augmentedJacobianFin cfg β σ, L)`,
and every truncation count `ℓ : ℕ`, there exists `α > 0` such that all `α' ∈ (0, α]` keep
`σ + α' • q_ℓ` strictly positive (`colConePos cfg.n ⊆ nonnegCone (Fin cfg.n)`) and satisfy the
Armijo–Goldstein sufficient-decrease inequality. -/
theorem exists_armijo_pos_step_paigeSaundersTGSVDStep
    (cfg : FDEMDevice) {r_g s_g : ℕ}
    {σ : Fin cfg.n → ℝ} (hσ : σ ∈ colConePos cfg.n)
    (bδ : MeasIdx cfg → ℂ) (ξ : Fin cfg.n → ℝ) {β : ℝ} (hβ : 0 < β)
    {β_g : Fin s_g → ℝ}
    {U : Matrix (Fin (augmentedRowDim cfg)) (Fin (augmentedRowDim cfg)) ℝ}
    {M : Matrix (Fin cfg.n) (Fin cfg.n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin (augmentedRowDim cfg)) ℝ)
    (hrsn : r_g + s_g ≤ cfg.n) (hrsm : r_g + s_g ≤ augmentedRowDim cfg)
    (hβ_pos : ∀ i : Fin s_g, 0 < β_g i)
    (hB_M : Uᵀ * augmentedJacobianFin cfg β σ * M =
      Matrix.padColsZero le_rfl
        (Matrix.gsvdSigmaB (augmentedRowDim cfg) cfg.n r_g s_g β_g))
    (ℓ : ℕ) :
    let q := paigeSaundersTGSVDStep hrsm U M β_g (augmentedResidualFin cfg bδ ξ β σ) ℓ
    ∃ α > 0, ∀ α' ∈ Set.Ioc 0 α,
      σ + α' • q ∈ colConePos cfg.n ∧
      σ + α' • q ∈ nonnegCone (Fin cfg.n) ∧
      euclidNormSq (augmentedResidual cfg bδ ξ β σ) -
        euclidNormSq (augmentedResidual cfg bδ ξ β (σ + α' • q)) ≥
      (1 / 2 : ℝ) * α' * euclidNormSq (augmentedJacobian cfg β σ *ᵥ q) := by
  intro q
  by_cases hq : q = 0
  · refine ⟨1, zero_lt_one, fun α' _ ↦ ?_⟩
    rw [hq, smul_zero, add_zero, Matrix.mulVec_zero, euclidNormSq_zero, mul_zero, sub_self]
    exact ⟨hσ, colConePos_subset_nonnegCone cfg.n hσ, le_rfl⟩
  · have hJq_nz : 0 < euclidNormSq (augmentedJacobian cfg β σ *ᵥ q) := by
      rw [euclidNormSq_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, dotProduct_comm]
      simpa only [star_trivial] using
        (posDef_augmentedJacobian_transpose_mul_self cfg hβ σ).dotProduct_mulVec_pos hq
    have hproj := euclidNormSq_mulVec_paigeSaundersTGSVDStep_eq_neg_dotProduct
      hU hrsn hrsm hβ_pos hB_M (augmentedResidualFin cfg bδ ξ β σ) ℓ
    change euclidNormSq (augmentedJacobianFin cfg β σ *ᵥ q) =
      -dotProduct (augmentedJacobianFin cfg β σ *ᵥ q) (augmentedResidualFin cfg bδ ξ β σ) at hproj
    rw [euclidNormSq_augmentedJacobianFin_mulVec,
      dotProduct_augmentedJacobianFin_mulVec_augmentedResidualFin] at hproj
    obtain ⟨α, hα_pos, hα⟩ := exists_armijo_pos_step_colConePos cfg hσ bδ ξ q (by norm_num)
      hJq_nz (by linarith : (1 : ℝ) * euclidNormSq (augmentedJacobian cfg β σ *ᵥ q) ≤ _)
    exact ⟨α, hα_pos, fun α' hα' ↦
      ⟨(hα α' hα').1, colConePos_subset_nonnegCone cfg.n (hα α' hα').1, (hα α' hα').2⟩⟩

end ArmijoGoldstein

/-! ### Section 5: Joint intended-domain non-vacuity witness -/

section JointWitness

private def testFDEMDeviceTwo : FDEMDevice where
  n := 2; hn := Nat.zero_lt_two; mρ := 1; mh := 1; mω := 1
  d := fun _ ↦ 1; hd := fun _ ↦ zero_lt_one
  μ₀ := vacuumPermeability; hμ₀ := vacuumPermeability_pos
  ρ := fun _ ↦ 1; hρ := fun _ ↦ zero_lt_one
  h := fun _ ↦ 1; hh := fun _ ↦ zero_lt_one
  ω := fun _ ↦ 1; hω := fun _ ↦ zero_lt_one

private lemma testFDEM_residual_vals :
    let cfg := testFDEMDeviceTwo
    let σ : Fin cfg.n → ℝ := fun _ ↦ 1
    let bδ : MeasIdx cfg → ℂ := fdemVec cfg σ
    let ξ : Fin cfg.n → ℝ := fun i ↦ if i.1 = 0 then 2 else 1
    let β : ℝ := 1
    (∀ p : MeasIdx cfg ⊕ MeasIdx cfg, augmentedResidual cfg bδ ξ β σ (Sum.inl p) = 0) ∧
    (∀ k : Fin cfg.n, augmentedResidual cfg bδ ξ β σ (Sum.inr k) = if k.1 = 0 then -1 else 0) := by
  intro cfg σ bδ ξ β
  refine ⟨fun p ↦ by rcases p with p | p <;> simp [bδ], fun k ↦ ?_⟩
  rw [augmentedResidual_inr]
  by_cases hk : k.1 = 0 <;> simp only [β, σ, ξ, hk, ↓reduceIte, Real.sqrt_one, one_mul] <;> norm_num

/-- Joint intended-domain non-vacuity witness on a two-layer physical FDEM survey (`cfg.n = 2`,
`cfg.μ₀ = vacuumPermeability`) witnessing both the nonzero normal-equation Gauss–Newton step and
a Paige–Saunders TGSVD decomposition (`L = 1`) whose full step equals `q ≠ 0` and whose every
truncation level `ℓ : ℕ` admits a positive open-orthant Armijo–Goldstein step `α > 0`. -/
theorem exists_gaussNewton_step_witness :
    ∃ (cfg : FDEMDevice) (σ : Fin cfg.n → ℝ) (bδ : MeasIdx cfg → ℂ)
      (ξ q : Fin cfg.n → ℝ) (β : ℝ),
      cfg.n = 2 ∧ cfg.μ₀ = vacuumPermeability ∧
      0 < β ∧ σ ∈ colConePos cfg.n ∧ q ≠ 0 ∧
      ((augmentedJacobian cfg β σ)ᵀ * augmentedJacobian cfg β σ) *ᵥ q =
        -((augmentedJacobian cfg β σ)ᵀ *ᵥ augmentedResidual cfg bδ ξ β σ) ∧
      (augmentedJacobian cfg β σ).IsLeastSquaresSol
        (WithLp.toLp 2 (-augmentedResidual cfg bδ ξ β σ)) (WithLp.toLp 2 q) ∧
      (∃ α > 0, ∀ α' ∈ Set.Ioc 0 α,
        σ + α' • q ∈ colConePos cfg.n ∧
        euclidNormSq (augmentedResidual cfg bδ ξ β σ) -
          euclidNormSq (augmentedResidual cfg bδ ξ β (σ + α' • q)) ≥
        (1 / 2 : ℝ) * α' * euclidNormSq (augmentedJacobian cfg β σ *ᵥ q)) ∧
      ∃ (r_g s_g : ℕ) (β_g γ_g : Fin s_g → ℝ)
        (U : Matrix (Fin (augmentedRowDim cfg)) (Fin (augmentedRowDim cfg)) ℝ)
        (V M : Matrix (Fin cfg.n) (Fin cfg.n) ℝ)
        (hrsm : r_g + s_g ≤ augmentedRowDim cfg),
        U ∈ Matrix.orthogonalGroup (Fin (augmentedRowDim cfg)) ℝ ∧
        V ∈ Matrix.orthogonalGroup (Fin cfg.n) ℝ ∧ IsUnit M ∧ r_g + s_g = cfg.n ∧
        Uᵀ * augmentedJacobianFin cfg β σ * M =
          Matrix.padColsZero le_rfl
            (Matrix.gsvdSigmaB (augmentedRowDim cfg) cfg.n r_g s_g β_g) ∧
        Vᵀ * (1 : Matrix (Fin cfg.n) (Fin cfg.n) ℝ) * M =
          Matrix.padColsZero le_rfl (Matrix.gsvdSigmaC cfg.n cfg.n r_g s_g γ_g) ∧
        paigeSaundersTGSVDStep hrsm U M β_g (augmentedResidualFin cfg bδ ξ β σ) s_g = q ∧
        (∀ ℓ : ℕ,
          let q_ℓ := paigeSaundersTGSVDStep hrsm U M β_g (augmentedResidualFin cfg bδ ξ β σ) ℓ
          ∃ α > 0, ∀ α' ∈ Set.Ioc 0 α,
            σ + α' • q_ℓ ∈ colConePos cfg.n ∧
            σ + α' • q_ℓ ∈ nonnegCone (Fin cfg.n) ∧
            euclidNormSq (augmentedResidual cfg bδ ξ β σ) -
              euclidNormSq (augmentedResidual cfg bδ ξ β (σ + α' • q_ℓ)) ≥
            (1 / 2 : ℝ) * α' * euclidNormSq (augmentedJacobian cfg β σ *ᵥ q_ℓ)) := by
  let cfg := testFDEMDeviceTwo
  let σ : Fin cfg.n → ℝ := fun _ ↦ 1
  let bδ : MeasIdx cfg → ℂ := fdemVec cfg σ
  let ξ : Fin cfg.n → ℝ := fun i ↦ if i.1 = 0 then 2 else 1
  let β : ℝ := 1
  have hσ : σ ∈ colConePos cfg.n := fun _ ↦ zero_lt_one
  obtain ⟨q, ⟨hq_norm, hq_ls⟩, hq_uniq⟩ :=
    existsUnique_leastSquares_augmentedJacobian cfg bδ ξ zero_lt_one σ
  obtain ⟨hr_inl, hr_inr⟩ := testFDEM_residual_vals
  have hrhs0 : (-((augmentedJacobian cfg β σ)ᵀ *ᵥ augmentedResidual cfg bδ ξ β σ))
      ⟨0, cfg.hn⟩ = 1 := by
    rw [Pi.neg_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hs1 : ∑ p : MeasIdx cfg ⊕ MeasIdx cfg,
        (augmentedJacobian cfg β σ)ᵀ ⟨0, cfg.hn⟩ (Sum.inl p) *
          augmentedResidual cfg bδ ξ β σ (Sum.inl p) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by rw [hr_inl p, mul_zero]
    have hs2 : ∑ k : Fin cfg.n,
        (augmentedJacobian cfg β σ)ᵀ ⟨0, cfg.hn⟩ (Sum.inr k) *
          augmentedResidual cfg bδ ξ β σ (Sum.inr k) = -1 := by
      rw [Finset.sum_eq_single ⟨0, cfg.hn⟩]
      · rw [Matrix.transpose_apply, augmentedJacobian_inr, hr_inr ⟨0, cfg.hn⟩]; simp [β]
      · intro k _ hk; rw [Matrix.transpose_apply, augmentedJacobian_inr]
        split_ifs with h
        · exact absurd h hk
        · rw [zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs1, hs2, zero_add]; norm_num
  have hq_ne : q ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.mulVec_zero] at hq_norm
    have hval := congrFun hq_norm ⟨0, cfg.hn⟩
    change (0 : ℝ) = (-((augmentedJacobian cfg β σ)ᵀ *ᵥ augmentedResidual cfg bδ ξ β σ))
      ⟨0, cfg.hn⟩ at hval
    rw [hrhs0] at hval; norm_num at hval
  obtain ⟨α, hα_pos, hα⟩ := exists_armijo_pos_step_normalEq cfg hσ bδ ξ q zero_lt_one hq_ne hq_norm
  obtain ⟨_, _, r_g, s_g, β_g, γ_g, U, V, M, hrsm, hU, hV, hM, hrs_eq, _, hbg, _, _,
    hB_M, hC_M, hfull⟩ := exists_paigeSaundersTGSVD_augmentedJacobian cfg zero_lt_one σ
      (1 : Matrix (Fin cfg.n) (Fin cfg.n) ℝ)
  have hfull_norm : ((augmentedJacobian cfg β σ)ᵀ * augmentedJacobian cfg β σ) *ᵥ
      paigeSaundersTGSVDStep hrsm U M β_g (augmentedResidualFin cfg bδ ξ β σ) s_g =
      -((augmentedJacobian cfg β σ)ᵀ *ᵥ augmentedResidual cfg bδ ξ β σ) := by
    have hn := ((isNullSpaceMin_iff_normalEq _ _ _ _).mp
      (hfull (augmentedResidualFin cfg bδ ξ β σ))).1
    rwa [augmentedJacobianFin_transpose_mul_self,
      augmentedJacobianFin_transpose_mulVec_augmentedResidualFin] at hn
  have hfull_eq :
      paigeSaundersTGSVDStep hrsm U M β_g (augmentedResidualFin cfg bδ ξ β σ) s_g = q :=
    hq_uniq _ ⟨hfull_norm,
      (isLeastSquaresSol_augmentedJacobian_iff_normalEq cfg bδ ξ β σ _).mpr hfull_norm⟩
  exact ⟨cfg, σ, bδ, ξ, q, β, rfl, rfl, zero_lt_one, hσ, hq_ne, hq_norm, hq_ls,
    ⟨α, hα_pos, hα⟩, r_g, s_g, β_g, γ_g, U, V, M, hrsm, hU, hV, hM, hrs_eq, hB_M, hC_M,
    hfull_eq, fun ℓ ↦ exists_armijo_pos_step_paigeSaundersTGSVDStep cfg hσ bδ ξ zero_lt_one
      hU hrs_eq.le hrsm (fun i ↦ (hbg i).1) hB_M ℓ⟩

end JointWitness

end Papers.arxiv_2107_00384

end

end

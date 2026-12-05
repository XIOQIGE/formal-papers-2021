module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perfect Y. Gidisu, Michiel E. Hochstenbach,
   "A Generalized CUR decomposition for matrix pairs", arXiv:2107.03126,
   https://arxiv.org/abs/2107.03126, DOI: https://doi.org/10.1137/21m1432119. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.VanLoanGsvd
public import PaperLib.NumericalAnalysis.LinearAlgebra.DeimCur

/-!
# Source Discrepancy Counterexamples for `arXiv:2107.03126`

Concrete full-rank and orthonormal-column counterexamples on genuine matrix and Euclidean space
carriers demonstrating five statement and proof discrepancies in
`gcur.tex` (`arXiv:2107.03126`) while satisfying all standing
assumptions of the paper, inside `namespace Papers.arxiv_2107_03126`.

## Main declarations

* `Papers.arxiv_2107_03126.errata_pp4_lower_bound_counterexample`: `3 × 3` full-rank
  counterexample to the $\gamma_{k+1}$ spectral lower bound in Proposition 4.5 (``,
  `gcur.tex:513`).
* `Papers.arxiv_2107_03126.errata_pp4b_square_counterexample`: `3 × 3` full-rank counterexample
  to the $\gamma_{k+1}$ spectral lower bound in Proposition 4.6 (``, `gcur.tex:544`).
* `Papers.arxiv_2107_03126.errata_pp4b_tall_counterexample`: `3 × 2` (`m > n`, `k + 1 = n`)
  full-rank counterexample showing that even replacing $\gamma_{k+1}$ by $\gamma_n$ fails in
  Proposition 4.6 (``) when $m > n$ (`gcur.tex:544`).
* `Papers.arxiv_2107_03126.errata_sec42_proof_equality_counterexample`: `3 × 3` diagonal
  counterexample showing that the spectral-norm additivity equalities used in the Proposition 4.3
  proof (`gcur.tex:464, 472`) do not hold in general.
* `Papers.arxiv_2107_03126.errata_middle_spectral_norm_counterexample`: `2 × 2` full-rank
  counterexample showing that the Frobenius-optimal middle matrix $M_A = C_A^+ A R_A^+$ need not
  minimize the spectral 2-norm $\lVert A - C M R \rVert_2$ (`gcur.tex:371`).
* `Papers.arxiv_2107_03126.errata_pp3_repeated_singular_values_counterexample`: `3 × 3` full-rank
  counterexample with $B = I_3$, $k = 2$, and $\psi_1 = \psi_2 = 2 \neq 1 = \psi_3$ showing that an
  arbitrary ordered thin SVD $S$ of $A = A B^{-1}$ can induce strictly different DEIM indices and
  column factor $C$ than the GSVD $D$ (Proposition 4.2, ``, `gcur.tex:374`).

## Source correspondence

Read against `gcur.tex` (`arXiv:2107.03126`):

* Line 371 (``, middle-matrix 2-norm optimality prose):
  `Papers.arxiv_2107_03126.errata_middle_spectral_norm_counterexample`.
* Line 374 (``, Proposition 4.2 with repeated singular values within top $k$):
  `Papers.arxiv_2107_03126.errata_pp3_repeated_singular_values_counterexample`.
* Lines 464 and 472 (Section 4.2, Proposition 4.3 proof spectral-norm additivity equalities):
  `Papers.arxiv_2107_03126.errata_sec42_proof_equality_counterexample`.
* Line 513 (``, Proposition 4.5 right DEIM-GSVD spectral lower bound):
  `Papers.arxiv_2107_03126.errata_pp4_lower_bound_counterexample`.
* Line 544 (``, Proposition 4.6 left DEIM-GSVD spectral lower bound):
  `Papers.arxiv_2107_03126.errata_pp4b_square_counterexample`,
  `Papers.arxiv_2107_03126.errata_pp4b_tall_counterexample`.

## Formalization Notes

* Proposition 4.2 (``, `gcur.tex:374`, alongside standing assumption `gcur.tex:201`
  $\psi_k \ne \psi_{k+1}$): when singular values repeat among the top $k$
  ($\psi_1 = \dots = \psi_k > \psi_{k+1}$), an arbitrary ordered thin SVD $S$ of $A B^{-1}$ (or $A$)
  need not yield the same DEIM indices or CUR factors as the GSVD $D$, even though the GSVD-induced
  SVD $S_{\mathrm{ind}} = (U, \Gamma \Sigma^{-1}, V)$ always matches.
* Proposition 4.5 (``, `gcur.tex:513`): the proof bounds
  $\sigma_{\min}(\widehat{\Gamma} T_{22}^{\top})$ below using $\gamma_{k+1}$ rather than the
  smallest trailing generalized singular value $\gamma_n$; for $k + 1 < n$, the stated
  $\gamma_{k+1}$ lower bound can fail strictly.
* Proposition 4.6 (``, `gcur.tex:544`): the stated $\gamma_{k+1}$ lower bound omits
  both the $\gamma_n$-vs-$\gamma_{k+1}$ distinction (for $k + 1 < n$) and the rectangular ambient
  gap when $m > n$ ($\widehat{U} \in \mathbb{R}^{m \times (n-k)}$ need not span the full
  $(m-k)$-dim complement of $U_k$, so even the $\gamma_n$ lower bound can fail for $m > n$).
* Proposition 4.3 proof (`gcur.tex:464, 472`): the squared spectral norm of an orthogonal-range
  decomposition satisfies $\le$ rather than $=$ in general, although both target inequalities in
  Proposition 4.3 itself remain valid.
* Section 4.1 middle-matrix prose (`gcur.tex:371`): $M_A = (C_A^{\top} C_A)^{-1} C_A^{\top} A
  R_A^{\top} (R_A R_A^{\top})^{-1} = C_A^+ A R_A^+$ minimizes $\lVert A - C M R \rVert_F$ and
  each sequential projection step is optimal in the 2-norm, but $M_A$ need not minimize the
  joint spectral 2-norm $\lVert A - C M R \rVert_2$.
-/

public section

namespace Papers.arxiv_2107_03126

open Matrix

section Helpers

private lemma isOrthonormalCols_minSingularValue_eq_one {m n : ℕ} [NeZero n]
    {Q : Matrix (Fin m) (Fin n) ℝ} (hQ : Q.IsOrthonormalCols) :
    Q.minSingularValue = 1 := by
  rw [minSingularValue_eq_singularValue, Fintype.card_fin]
  have hmul : Q = Q * (1 : Matrix (Fin n) (Fin n) ℝ) := (Matrix.mul_one Q).symm
  conv_lhs => rw [hmul]
  rw [hQ.singularValue_mul_left]
  have hanti : Antitone (fun _ : Fin n ↦ (1 : ℝ)) := fun _ _ _ ↦ le_rfl
  simpa only [Matrix.diagonal_one] using
    singularValue_diagonal_of_antitone (fun _ ↦ zero_le_one) hanti
      ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩

private lemma spectralNorm_finOne (M : Matrix (Fin 1) (Fin 1) ℝ) :
    spectralNorm M = |M 0 0| := by
  have hdiag : M = Matrix.diagonal (fun _ ↦ M 0 0) := by
    ext i j; fin_cases i; fin_cases j; simp
  conv_lhs => rw [hdiag]
  rw [spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_) ?_
  · fin_cases i; simp [Real.norm_eq_abs]
  · simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun _ : Fin 1 ↦ M 0 0) 0

private lemma isUnit_and_inv_finOne (M : Matrix (Fin 1) (Fin 1) ℝ) (h0 : M 0 0 ≠ 0) :
    IsUnit M ∧ M⁻¹ = Matrix.of (fun _ _ ↦ (M 0 0)⁻¹) := by
  have hunit : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
    exact Ne.isUnit h0
  refine ⟨hunit, Matrix.inv_eq_right_inv ?_⟩
  ext i j; fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_inv_cancel₀ h0]

private lemma rank_eq_card_of_mulVec_inj {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (h : Function.Injective M.mulVec) : M.rank = n := by
  have hlin : Function.Injective M.mulVecLin := h
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hlin, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

private lemma deimDetIndices_finOne_eq {m : ℕ} [NeZero m] (U : Matrix (Fin m) (Fin 1) ℝ)
    (i₀ : Fin m) (hle : ∀ k : Fin m, |U k 0| ≤ |U i₀ 0|)
    (hmin : ∀ k : Fin m, |U k 0| = |U i₀ 0| → i₀ ≤ k) :
    deimDetIndices U = fun _ ↦ i₀ := by
  funext j
  rw [Subsingleton.elim j (Fin.last 0)]
  rw [deimDetIndices_def, deimDetIndicesPrefix_succ, deimDetGreedyStep_def, Fin.snoc_last]
  let r : Fin m → ℝ := deimResidual (deimPrefixMatrix U 0 (by decide))
    (deimDetIndicesPrefix U 0 (by decide)) (fun i ↦ U i ⟨0, by decide⟩)
  have hr : ∀ k : Fin m, r k = U k 0 := fun k ↦ by
    simp [r, deimResidual_def]
  have hmax : ∀ k : Fin m, |r k| ≤ |r i₀| := fun k ↦ by
    simpa only [hr] using hle k
  refine le_antisymm (deimSmallestArgmax_le_of_le r hmax) (hmin _ ?_)
  exact le_antisymm (by simpa only [hr] using hle _)
    (by simpa only [hr] using le_abs_deimSmallestArgmax r i₀)

private lemma deimDetIndices_finThree_two_eq (M : Matrix (Fin 3) (Fin 2) ℝ) (i₀ i₁ : Fin 3)
    (h0 : ∀ k : Fin 3, k ≠ i₀ → |M k 0| < |M i₀ 0|) (hne0 : M i₀ 0 ≠ 0)
    (h1 : ∀ k : Fin 3, k ≠ i₁ →
      |M k 1 - M k 0 * ((M i₀ 0)⁻¹ * M i₀ 1)| <
        |M i₁ 1 - M i₁ 0 * ((M i₀ 0)⁻¹ * M i₀ 1)|) :
    deimDetIndices M = ![i₀, i₁] := by
  have hargmax : ∀ (r : Fin 3 → ℝ) (a : Fin 3), (∀ k, k ≠ a → |r k| < |r a|) →
      deimSmallestArgmax r = a := fun r a ha ↦ by
    by_contra hne
    exact absurd (le_abs_deimSmallestArgmax r a) (not_le_of_gt (ha _ hne))
  have hp1 : deimDetIndicesPrefix M 1 (by decide : 1 ≤ 2) = fun _ ↦ i₀ := by
    funext a
    rw [Subsingleton.elim a (Fin.last 0), deimDetIndicesPrefix_succ, deimDetGreedyStep_def,
      Fin.snoc_last]
    refine hargmax _ i₀ fun k hk ↦ ?_
    simpa [deimResidual_def] using h0 k hk
  let M₁ : Matrix (Fin 3) (Fin 1) ℝ := deimPrefixMatrix M 1 (by decide : 1 ≤ 2)
  let p₁ : Fin 1 → Fin 3 := deimDetIndicesPrefix M 1 (by decide : 1 ≤ 2)
  let E₁ : Matrix (Fin 3) (Fin 1) ℝ := deimSelectionMatrix p₁
  have hE1M1 : (E₁ᵀ * M₁) 0 0 = M i₀ 0 := by
    rw [show E₁ = deimSelectionMatrix p₁ from rfl, transpose_deimSelectionMatrix_mul]
    simp [M₁, p₁, hp1]
  obtain ⟨_, hE1M1_inv⟩ := isUnit_and_inv_finOne (E₁ᵀ * M₁) (by rw [hE1M1]; exact hne0)
  have hE1M1_inv' : (E₁ᵀ * M₁)⁻¹ = Matrix.of (fun _ _ : Fin 1 ↦ (M i₀ 0)⁻¹) := by
    rw [hE1M1_inv, hE1M1]
  have hres : ∀ k : Fin 3,
      deimResidual M₁ p₁ (fun i ↦ M i ⟨1, by decide⟩) k =
        M k 1 - M k 0 * ((M i₀ 0)⁻¹ * M i₀ 1) := fun k ↦ by
    rw [deimResidual_def]
    change M k 1 - (M₁ *ᵥ ((E₁ᵀ * M₁)⁻¹ *ᵥ (E₁ᵀ *ᵥ (fun i ↦ M i ⟨1, by decide⟩)))) k = _
    rw [hE1M1_inv', transpose_deimSelectionMatrix_mulVec]
    simp [M₁, p₁, hp1, mulVec, dotProduct]
  have hi0 : deimDetIndices M 0 = i₀ := by
    rw [deimDetIndices_def, deimDetIndicesPrefix_succ, deimDetGreedyStep_def,
      show (0 : Fin 2) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc, hp1]
  have hi1 : deimDetIndices M 1 = i₁ := by
    rw [deimDetIndices_def, deimDetIndicesPrefix_succ, deimDetGreedyStep_def,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
    refine hargmax _ i₁ fun k hk ↦ ?_
    change |deimResidual M₁ p₁ (fun i ↦ M i ⟨1, by decide⟩) k| <
      |deimResidual M₁ p₁ (fun i ↦ M i ⟨1, by decide⟩) i₁|
    rw [hres k, hres i₁]
    exact h1 k hk
  funext j
  fin_cases j <;> simp [hi0, hi1]

private lemma spectralNorm_sq_le_of_forall {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x : EuclideanSpace ℝ (Fin n), ‖M.toEuclideanLin x‖ ^ 2 ≤ c * ‖x‖ ^ 2) :
    spectralNorm M ^ 2 ≤ c := by
  have hle : spectralNorm M ≤ Real.sqrt c :=
    (spectralNorm_le_iff (Real.sqrt_nonneg c)).mpr fun x ↦
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg x))).mp <| by
        rw [mul_pow, Real.sq_sqrt hc]
        exact h x
  exact (pow_le_pow_left₀ (spectralNorm_nonneg M) hle 2).trans_eq (Real.sq_sqrt hc)

private lemma le_spectralNorm_sq_of_witness {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0)
    (h : c * ‖x‖ ^ 2 ≤ ‖M.toEuclideanLin x‖ ^ 2) :
    c ≤ spectralNorm M ^ 2 := by
  have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_spectralNorm M x) 2
  rw [mul_pow] at h1
  exact le_of_mul_le_mul_right (h.trans h1) hxpos

private lemma norm_toEuclideanLin_sq_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖M.toEuclideanLin x‖ ^ 2 = ∑ i : Fin m, (∑ j : Fin n, M i j * x j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

private lemma spectralNorm_diag_zero_four_fifths_25_52 :
    spectralNorm (Matrix.diagonal (![0, 4 / 5, 25 / 52] : Fin 3 → ℝ)) = 4 / 5 := by
  rw [spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
  · fin_cases i <;> norm_num
  · simpa only [Real.norm_eq_abs] using
      (by norm_num : (4 / 5 : ℝ) ≤ ‖(![0, 4 / 5, 25 / 52] : Fin 3 → ℝ) 1‖).trans
        (norm_le_pi_norm (![0, 4 / 5, 25 / 52] : Fin 3 → ℝ) 1)

private lemma gsvd_three_params_ok :
    let γ : Fin 3 → ℝ := ![12 / 13, 4 / 5, 5 / 13]
    let σ : Fin 3 → ℝ := ![5 / 13, 3 / 5, 12 / 13]
    (∀ i, 0 ≤ γ i ∧ γ i ≤ 1) ∧ (∀ i, 0 ≤ σ i ∧ σ i ≤ 1) ∧
      (∀ i, γ i ^ 2 + σ i ^ 2 = 1) ∧ Antitone γ ∧ Monotone σ ∧
      (∀ i, 0 < γ i) ∧ (∀ i, 0 < σ i) := by
  intro γ σ
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> norm_num [γ]
  · fin_cases i <;> norm_num [σ]
  · fin_cases i <;> norm_num [γ, σ]
  · rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    have h : i ≤ j := Fin.mk_le_mk.mp hij
    dsimp only [γ]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      first | (norm_num; done) | omega
  · rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    have h : i ≤ j := Fin.mk_le_mk.mp hij
    dsimp only [σ]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      first | (norm_num; done) | omega
  · fin_cases i <;> norm_num [γ]
  · fin_cases i <;> norm_num [σ]

private lemma qRot_orthonormalCols :
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![4 / 5, 0, -3 / 5], ![0, 1, 0], ![3 / 5, 0, 4 / 5]]
    Q.IsOrthonormalCols ∧ Q * Qᵀ = 1 := by
  intro Q
  have h1 : Qᵀ * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Matrix.of_apply, Fin.sum_univ_three] <;> norm_num
  have h2 : Q * Qᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Matrix.of_apply, Fin.sum_univ_three] <;> norm_num
  exact ⟨(Matrix.isOrthonormalCols_iff).mpr h1, h2⟩

end Helpers

/-- **Counterexample to the `γ_{k+1}` right DEIM-GSVD lower bound**: on a full-rank `3 × 3` GSVD
pair `(A, B)` with `γ = ![12/13, 4/5, 5/13]`, `σ = ![5/13, 3/5, 12/13]`, `U = V = 1`, `X = Y = Q`,
`T = 1`, `T₂₂ = 1`, and `k = 1`, deterministic DEIM selects `p = ![0]`, all GSVD and QR hypotheses
hold, and `spectralNorm (A - A * ℙ) = 4 / 5 < 1 =
γ₁ * T₂₂.minSingularValue * spectralNorm (Q₁ᵀ * P)⁻¹`. -/
theorem errata_pp4_lower_bound_counterexample :
    let γ : Fin 3 → ℝ := ![12 / 13, 4 / 5, 5 / 13]
    let σ : Fin 3 → ℝ := ![5 / 13, 3 / 5, 12 / 13]
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![4 / 5, 0, -3 / 5], ![0, 1, 0], ![3 / 5, 0, 4 / 5]]
    let T : Matrix (Fin 3) (Fin 3) ℝ := 1
    let T_22 : Matrix (Fin 2) (Fin 2) ℝ :=
      T.submatrix (fun j : Fin 2 ↦ ⟨1 + j.1, by omega⟩) (fun j : Fin 2 ↦ ⟨1 + j.1, by omega⟩)
    let D : VanLoanGSVD 3 3 3 := ⟨1, 1, Q, γ, σ⟩
    let A : Matrix (Fin 3) (Fin 3) ℝ := D.U * D.gammaMat * D.Yᵀ
    let B : Matrix (Fin 3) (Fin 3) ℝ := D.V * D.sigmaMat * D.Yᵀ
    let Q_1 : Matrix (Fin 3) (Fin 1) ℝ := leadingCols (by decide : 1 ≤ 3) Q
    let p : Fin 1 → Fin 3 := deimDetIndices (leadingCols (by decide : 1 ≤ 3) D.Y)
    let P : Matrix (Fin 3) (Fin 1) ℝ := deimSelectionMatrix p
    let ℙ : Matrix (Fin 3) (Fin 3) ℝ := P * (Q_1ᵀ * P)⁻¹ * Q_1ᵀ
    D.IsGSVD A B ∧ A.rank = 3 ∧ B.rank = 3 ∧
      Qᵀ * Q = 1 ∧ Q_1.IsOrthonormalCols ∧
      T.IsUpperTriangular ∧ (∀ i, 0 < T i i) ∧ D.Y = Q ∧ D.Y = Q * T ∧ T_22 = 1 ∧
      p = (fun _ ↦ 0) ∧ IsUnit (Q_1ᵀ * P) ∧ ℙ ≠ 0 ∧ ℙ ≠ 1 ∧
      spectralNorm (Q_1ᵀ * P)⁻¹ = 5 / 4 ∧
      T_22.minSingularValue = 1 ∧
      spectralNorm (A - A * ℙ) = 4 / 5 ∧
      spectralNorm (A - A * ℙ) <
        D.γ ⟨1, by decide⟩ * T_22.minSingularValue * spectralNorm (Q_1ᵀ * P)⁻¹ := by
  dsimp only
  let γ : Fin 3 → ℝ := ![12 / 13, 4 / 5, 5 / 13]
  let σ : Fin 3 → ℝ := ![5 / 13, 3 / 5, 12 / 13]
  let Q : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![4 / 5, 0, -3 / 5], ![0, 1, 0], ![3 / 5, 0, 4 / 5]]
  let T : Matrix (Fin 3) (Fin 3) ℝ := 1
  let T_22 : Matrix (Fin 2) (Fin 2) ℝ :=
    T.submatrix (fun j : Fin 2 ↦ ⟨1 + j.1, by omega⟩) (fun j : Fin 2 ↦ ⟨1 + j.1, by omega⟩)
  let D : VanLoanGSVD 3 3 3 := ⟨1, 1, Q, γ, σ⟩
  let A : Matrix (Fin 3) (Fin 3) ℝ := D.U * D.gammaMat * D.Yᵀ
  let B : Matrix (Fin 3) (Fin 3) ℝ := D.V * D.sigmaMat * D.Yᵀ
  let Q_1 : Matrix (Fin 3) (Fin 1) ℝ := leadingCols (by decide : 1 ≤ 3) Q
  let p : Fin 1 → Fin 3 := deimDetIndices (leadingCols (by decide : 1 ≤ 3) D.Y)
  let P : Matrix (Fin 3) (Fin 1) ℝ := deimSelectionMatrix p
  let ℙ : Matrix (Fin 3) (Fin 3) ℝ := P * (Q_1ᵀ * P)⁻¹ * Q_1ᵀ
  obtain ⟨hQ_orth, hQ_mul⟩ := qRot_orthonormalCols
  have hQ_gram : Qᵀ * Q = 1 := (Matrix.isOrthonormalCols_iff).mp hQ_orth
  have hQ_unit : IsUnit Q := ⟨⟨Q, Qᵀ, hQ_mul, hQ_gram⟩, rfl⟩
  have hDY : D.Y = Q := by
    rw [VanLoanGSVD.Y_def, show D.X = Q from rfl, Matrix.inv_eq_right_inv hQ_mul,
      Matrix.transpose_transpose]
  obtain ⟨hγ_b, hσ_b, hgs, hγ_anti, hσ_mono, hγ_pos, hσ_pos⟩ := gsvd_three_params_ok
  have hGSVD : D.IsGSVD A B :=
    ⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one, hQ_unit,
      hγ_b, hσ_b, hgs, hγ_anti, hσ_mono, rfl, rfl⟩
  have hArank : A.rank = 3 := hGSVD.rank_left_eq_iff_forall_gamma_pos.mpr hγ_pos
  have hBrank : B.rank = 3 := hGSVD.rank_right_eq_iff_forall_sigma_pos.mpr hσ_pos
  have hQ1_orth : Q_1.IsOrthonormalCols := hQ_orth.leadingCols (by decide : 1 ≤ 3)
  have hT_tri : T.IsUpperTriangular := Matrix.blockTriangular_one
  have hT_pos : ∀ i, 0 < T i i := fun _ ↦ by simp [T]
  have hT22 : T_22 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T_22, T]
  have hp : p = fun _ ↦ 0 := by
    refine deimDetIndices_finOne_eq (leadingCols (by decide : 1 ≤ 3) D.Y) 0 (fun k ↦ ?_)
      (fun k _ ↦ Fin.zero_le k)
    fin_cases k <;> simp [hDY, Q, leadingCols_apply]; norm_num
  have hQ1tP_entry : (Q_1ᵀ * P) 0 0 = 4 / 5 := by
    rw [show P = deimSelectionMatrix p from rfl, hp, Matrix.mul_apply, Fin.sum_univ_three]
    simp [Q_1, Q, leadingCols_apply, deimSelectionMatrix_apply]
  obtain ⟨hQ1tP_unit, hQ1tP_inv⟩ :=
    isUnit_and_inv_finOne (Q_1ᵀ * P) (by rw [hQ1tP_entry]; norm_num)
  have hQ1tP_inv_entry : (Q_1ᵀ * P)⁻¹ = Matrix.of (fun _ _ : Fin 1 ↦ (5 / 4 : ℝ)) := by
    rw [hQ1tP_inv, hQ1tP_entry]; norm_num
  have hnorm_inv : spectralNorm (Q_1ᵀ * P)⁻¹ = 5 / 4 := by
    rw [spectralNorm_finOne, hQ1tP_inv_entry]; norm_num
  have hT22_min : T_22.minSingularValue = 1 := by
    rw [hT22]; exact isOrthonormalCols_minSingularValue_eq_one Matrix.isOrthonormalCols_one
  have hℙ_ne0 : ℙ ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    dsimp only [ℙ] at h00
    rw [hQ1tP_inv_entry] at h00
    simp only [P, hp, Q_1, Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      Matrix.of_apply, leadingCols_apply, deimSelectionMatrix_apply, Fin.sum_univ_one] at h00
    norm_num at h00
  have hℙ_ne1 : ℙ ≠ 1 := by
    intro h1
    have h11 := congrFun (congrFun h1 1) 1
    dsimp only [ℙ] at h11
    rw [hQ1tP_inv_entry] at h11
    simp only [P, hp, Q_1, Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.of_apply, leadingCols_apply, deimSelectionMatrix_apply, Fin.sum_univ_one] at h11
    norm_num at h11
  have hres : A - A * ℙ = Matrix.diagonal ![0, 4 / 5, 25 / 52] := by
    have hAt : A = Matrix.diagonal γ * Qᵀ := by
      simp [A, D, VanLoanGSVD.gammaMat_def, hDY]
    dsimp only [ℙ]
    rw [hAt, hQ1tP_inv_entry]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [P, hp, Q_1, Q, γ, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Matrix.of_apply, leadingCols_apply, deimSelectionMatrix_apply,
        Fin.sum_univ_three, Fin.sum_univ_one] <;> norm_num
  have hnorm_res : spectralNorm (A - A * ℙ) = 4 / 5 := by
    rw [hres]; exact spectralNorm_diag_zero_four_fifths_25_52
  have hlt : spectralNorm (A - A * ℙ) <
      D.γ ⟨1, by decide⟩ * T_22.minSingularValue * spectralNorm (Q_1ᵀ * P)⁻¹ := by
    rw [hnorm_res, hT22_min, hnorm_inv]
    change (4 / 5 : ℝ) < (4 / 5 : ℝ) * 1 * (5 / 4)
    norm_num
  exact ⟨hGSVD, hArank, hBrank, hQ_gram, hQ1_orth, hT_tri, hT_pos, hDY,
    by rw [hDY, Matrix.mul_one], hT22, hp, hQ1tP_unit, hℙ_ne0, hℙ_ne1,
    hnorm_inv, hT22_min, hnorm_res, hlt⟩

/-- **Counterexample to the `γ_{k+1}` square left DEIM-GSVD lower bound**: on a full-rank `3 × 3`
GSVD pair `(A, B)` with `γ = ![12/13, 4/5, 5/13]`, `σ = ![5/13, 3/5, 12/13]`, `U = Q`, `V = 1`,
`X = Y = 1`, `T = 1`, and `k = 1`, deterministic DEIM selects `s = ![0]`, all GSVD and QR
hypotheses hold, and `spectralNorm (A - deimProj U₁ S * A) = 4 / 5 < 1 =
γ₁ * T_hat.minSingularValue * spectralNorm (Sᵀ * U₁)⁻¹`. -/
theorem errata_pp4b_square_counterexample :
    let γ : Fin 3 → ℝ := ![12 / 13, 4 / 5, 5 / 13]
    let σ : Fin 3 → ℝ := ![5 / 13, 3 / 5, 12 / 13]
    let U : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![4 / 5, 0, -3 / 5], ![0, 1, 0], ![3 / 5, 0, 4 / 5]]
    let T : Matrix (Fin 3) (Fin 3) ℝ := 1
    let D : VanLoanGSVD 3 3 3 := ⟨U, 1, 1, γ, σ⟩
    let A : Matrix (Fin 3) (Fin 3) ℝ := D.U * D.gammaMat * D.Yᵀ
    let B : Matrix (Fin 3) (Fin 3) ℝ := D.V * D.sigmaMat * D.Yᵀ
    let U_1 : Matrix (Fin 3) (Fin 1) ℝ := leadingCols (by decide : 1 ≤ 3) D.U
    let s : Fin 1 → Fin 3 := deimDetIndices U_1
    let S : Matrix (Fin 3) (Fin 1) ℝ := deimSelectionMatrix s
    let T_hat : Matrix (Fin 3) (Fin 2) ℝ := tailCols (by decide : 1 ≤ 3) T
    D.IsGSVD A B ∧ A.rank = 3 ∧ B.rank = 3 ∧
      T.IsUpperTriangular ∧ (∀ i, 0 < T i i) ∧ D.Y = 1 ∧ D.Y = 1 * T ∧
      U_1.IsOrthonormalCols ∧ s = (fun _ ↦ 0) ∧ IsUnit (Sᵀ * U_1) ∧
      deimProj U_1 S ≠ 0 ∧ deimProj U_1 S ≠ 1 ∧
      spectralNorm (Sᵀ * U_1)⁻¹ = 5 / 4 ∧
      T_hat.minSingularValue = 1 ∧
      spectralNorm (A - deimProj U_1 S * A) = 4 / 5 ∧
      spectralNorm (A - deimProj U_1 S * A) <
        D.γ ⟨1, by decide⟩ * T_hat.minSingularValue * spectralNorm (Sᵀ * U_1)⁻¹ := by
  dsimp only
  let γ : Fin 3 → ℝ := ![12 / 13, 4 / 5, 5 / 13]
  let σ : Fin 3 → ℝ := ![5 / 13, 3 / 5, 12 / 13]
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![4 / 5, 0, -3 / 5], ![0, 1, 0], ![3 / 5, 0, 4 / 5]]
  let T : Matrix (Fin 3) (Fin 3) ℝ := 1
  let D : VanLoanGSVD 3 3 3 := ⟨U, 1, 1, γ, σ⟩
  let A : Matrix (Fin 3) (Fin 3) ℝ := D.U * D.gammaMat * D.Yᵀ
  let B : Matrix (Fin 3) (Fin 3) ℝ := D.V * D.sigmaMat * D.Yᵀ
  let U_1 : Matrix (Fin 3) (Fin 1) ℝ := leadingCols (by decide : 1 ≤ 3) D.U
  let s : Fin 1 → Fin 3 := deimDetIndices U_1
  let S : Matrix (Fin 3) (Fin 1) ℝ := deimSelectionMatrix s
  let T_hat : Matrix (Fin 3) (Fin 2) ℝ := tailCols (by decide : 1 ≤ 3) T
  obtain ⟨hU_orth, _⟩ := qRot_orthonormalCols
  have hDY : D.Y = 1 := by
    rw [VanLoanGSVD.Y_def, show D.X = 1 from rfl, inv_one, Matrix.transpose_one]
  obtain ⟨hγ_b, hσ_b, hgs, hγ_anti, hσ_mono, hγ_pos, hσ_pos⟩ := gsvd_three_params_ok
  have hGSVD : D.IsGSVD A B :=
    ⟨hU_orth, Matrix.isOrthonormalCols_one, isUnit_one,
      hγ_b, hσ_b, hgs, hγ_anti, hσ_mono, rfl, rfl⟩
  have hArank : A.rank = 3 := hGSVD.rank_left_eq_iff_forall_gamma_pos.mpr hγ_pos
  have hBrank : B.rank = 3 := hGSVD.rank_right_eq_iff_forall_sigma_pos.mpr hσ_pos
  have hU1_orth : U_1.IsOrthonormalCols := hU_orth.leadingCols (by decide : 1 ≤ 3)
  have hs : s = fun _ ↦ 0 := by
    refine deimDetIndices_finOne_eq U_1 0 (fun k ↦ ?_) (fun k _ ↦ Fin.zero_le k)
    fin_cases k <;> simp [U_1, D, U, leadingCols_apply]; norm_num
  have hStU1_entry : (Sᵀ * U_1) 0 0 = 4 / 5 := by
    rw [show S = deimSelectionMatrix s from rfl, hs, Matrix.mul_apply, Fin.sum_univ_three]
    simp [U_1, D, U, leadingCols_apply, deimSelectionMatrix_apply]
  obtain ⟨hStU1_unit, hStU1_inv⟩ :=
    isUnit_and_inv_finOne (Sᵀ * U_1) (by rw [hStU1_entry]; norm_num)
  have hStU1_inv_entry : (Sᵀ * U_1)⁻¹ = Matrix.of (fun _ _ : Fin 1 ↦ (5 / 4 : ℝ)) := by
    rw [hStU1_inv, hStU1_entry]; norm_num
  have hnorm_inv : spectralNorm (Sᵀ * U_1)⁻¹ = 5 / 4 := by
    rw [spectralNorm_finOne, hStU1_inv_entry]; norm_num
  have hThat_min : T_hat.minSingularValue = 1 :=
    isOrthonormalCols_minSingularValue_eq_one
      (Matrix.isOrthonormalCols_one.tailCols (by decide : 1 ≤ 3))
  have hS_ne0 : deimProj U_1 S ≠ 0 := deimProj_ne_zero hStU1_unit
  have hS_ne1 : deimProj U_1 S ≠ 1 := by
    intro h1
    have h11 := congrFun (congrFun h1 1) 1
    rw [deimProj_def, hStU1_inv_entry] at h11
    simp only [U_1, D, U, S, hs, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.of_apply, leadingCols_apply, deimSelectionMatrix_apply, Fin.sum_univ_one] at h11
    norm_num at h11
  have hres : A - deimProj U_1 S * A = Matrix.diagonal ![0, 4 / 5, 25 / 52] := by
    have hAt : A = U * Matrix.diagonal γ := by
      simp [A, D, VanLoanGSVD.gammaMat_def, hDY]
    rw [hAt, deimProj_def, hStU1_inv_entry]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [U_1, D, U, S, hs, γ, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Matrix.of_apply, leadingCols_apply, deimSelectionMatrix_apply,
        Fin.sum_univ_three, Fin.sum_univ_one] <;> norm_num
  have hnorm_res : spectralNorm (A - deimProj U_1 S * A) = 4 / 5 := by
    rw [hres]; exact spectralNorm_diag_zero_four_fifths_25_52
  have hlt : spectralNorm (A - deimProj U_1 S * A) <
      D.γ ⟨1, by decide⟩ * T_hat.minSingularValue * spectralNorm (Sᵀ * U_1)⁻¹ := by
    rw [hnorm_res, hThat_min, hnorm_inv]
    change (4 / 5 : ℝ) < (4 / 5 : ℝ) * 1 * (5 / 4)
    norm_num
  exact ⟨hGSVD, hArank, hBrank, Matrix.blockTriangular_one, fun _ ↦ by simp,
    hDY, by rw [hDY, Matrix.mul_one], hU1_orth, hs, hStU1_unit, hS_ne0, hS_ne1,
    hnorm_inv, hThat_min, hnorm_res, hlt⟩

/-- **Counterexample to the rectangular (`m > n`) left DEIM-GSVD lower bound**: for
`m = 3 > 2 = n`, `d = 2`, `k = 1` (so `k + 1 = n` and `γ_{k+1} = γ_n`), `γ = ![12/13, 4/5]`,
`σ = ![5/13, 3/5]`, `U = ![![3/5, 0], ![0, 1], ![4/5, 0]]`, and `V = X = Y = T = 1`, deterministic
DEIM selects `s = ![2]`, all GSVD and QR hypotheses hold, and
`spectralNorm (A - deimProj U₁ S * A) = 4 / 5 < 1 =
γ₁ * T_hat.minSingularValue * spectralNorm (Sᵀ * U₁)⁻¹`. -/
theorem errata_pp4b_tall_counterexample :
    let γ : Fin 2 → ℝ := ![12 / 13, 4 / 5]
    let σ : Fin 2 → ℝ := ![5 / 13, 3 / 5]
    let U : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![3 / 5, 0], ![0, 1], ![4 / 5, 0]]
    let T : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : VanLoanGSVD 3 2 2 := ⟨U, 1, 1, γ, σ⟩
    let A : Matrix (Fin 3) (Fin 2) ℝ := D.U * D.gammaMat * D.Yᵀ
    let B : Matrix (Fin 2) (Fin 2) ℝ := D.V * D.sigmaMat * D.Yᵀ
    let U_1 : Matrix (Fin 3) (Fin 1) ℝ := leadingCols (by decide : 1 ≤ 2) D.U
    let s : Fin 1 → Fin 3 := deimDetIndices U_1
    let S : Matrix (Fin 3) (Fin 1) ℝ := deimSelectionMatrix s
    let T_hat : Matrix (Fin 2) (Fin 1) ℝ := tailCols (by decide : 1 ≤ 2) T
    D.IsGSVD A B ∧ A.rank = 2 ∧ B.rank = 2 ∧
      T.IsUpperTriangular ∧ (∀ i, 0 < T i i) ∧ D.Y = 1 ∧ D.Y = 1 * T ∧
      U_1.IsOrthonormalCols ∧ s = (fun _ ↦ 2) ∧ IsUnit (Sᵀ * U_1) ∧
      deimProj U_1 S ≠ 0 ∧ deimProj U_1 S ≠ 1 ∧
      spectralNorm (Sᵀ * U_1)⁻¹ = 5 / 4 ∧
      T_hat.minSingularValue = 1 ∧
      spectralNorm (A - deimProj U_1 S * A) = 4 / 5 ∧
      spectralNorm (A - deimProj U_1 S * A) <
        D.γ ⟨1, by decide⟩ * T_hat.minSingularValue * spectralNorm (Sᵀ * U_1)⁻¹ := by
  dsimp only
  let γ : Fin 2 → ℝ := ![12 / 13, 4 / 5]
  let σ : Fin 2 → ℝ := ![5 / 13, 3 / 5]
  let U : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![3 / 5, 0], ![0, 1], ![4 / 5, 0]]
  let T : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D : VanLoanGSVD 3 2 2 := ⟨U, 1, 1, γ, σ⟩
  let A : Matrix (Fin 3) (Fin 2) ℝ := D.U * D.gammaMat * D.Yᵀ
  let B : Matrix (Fin 2) (Fin 2) ℝ := D.V * D.sigmaMat * D.Yᵀ
  let U_1 : Matrix (Fin 3) (Fin 1) ℝ := leadingCols (by decide : 1 ≤ 2) D.U
  let s : Fin 1 → Fin 3 := deimDetIndices U_1
  let S : Matrix (Fin 3) (Fin 1) ℝ := deimSelectionMatrix s
  let T_hat : Matrix (Fin 2) (Fin 1) ℝ := tailCols (by decide : 1 ≤ 2) T
  have hU_orth : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Matrix.of_apply, Fin.sum_univ_three] <;> norm_num
  have hDY : D.Y = 1 := by
    rw [VanLoanGSVD.Y_def, show D.X = 1 from rfl, inv_one, Matrix.transpose_one]
  have hγ_b : ∀ i, 0 ≤ γ i ∧ γ i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [γ]
  have hσ_b : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hgs : ∀ i, γ i ^ 2 + σ i ^ 2 = 1 := fun i ↦ by fin_cases i <;> norm_num [γ, σ]
  have hγ_anti : Antitone γ := fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
    have h : i ≤ j := Fin.mk_le_mk.mp hij
    dsimp only [γ]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      first | (norm_num; done) | omega
  have hσ_mono : Monotone σ := fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
    have h : i ≤ j := Fin.mk_le_mk.mp hij
    dsimp only [σ]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      first | (norm_num; done) | omega
  have hGSVD : D.IsGSVD A B :=
    ⟨hU_orth, Matrix.isOrthonormalCols_one, isUnit_one,
      hγ_b, hσ_b, hgs, hγ_anti, hσ_mono, rfl, rfl⟩
  have hArank : A.rank = 2 := hGSVD.rank_left_eq_iff_forall_gamma_pos.mpr fun i ↦ by
    fin_cases i <;> dsimp only [D] <;> norm_num [γ]
  have hBrank : B.rank = 2 := hGSVD.rank_right_eq_iff_forall_sigma_pos.mpr fun i ↦ by
    fin_cases i <;> dsimp only [D] <;> norm_num [σ]
  have hU1_orth : U_1.IsOrthonormalCols := hU_orth.leadingCols (by decide : 1 ≤ 2)
  have hs : s = fun _ ↦ 2 := by
    refine deimDetIndices_finOne_eq U_1 2 (fun k ↦ ?_) (fun k hk ↦ ?_)
    · fin_cases k <;> simp [U_1, D, U, leadingCols_apply]; norm_num
    · fin_cases k <;>
        first
        | exact le_rfl
        | (exfalso
           simp only [U_1, D, U, leadingCols_apply, Matrix.of_apply, Matrix.cons_val_zero,
             Matrix.cons_val, Fin.castLE_zero] at hk
           norm_num at hk)
  have hStU1_entry : (Sᵀ * U_1) 0 0 = 4 / 5 := by
    rw [show S = deimSelectionMatrix s from rfl, hs, Matrix.mul_apply, Fin.sum_univ_three]
    simp [U_1, D, U, leadingCols_apply, deimSelectionMatrix_apply]
  obtain ⟨hStU1_unit, hStU1_inv⟩ :=
    isUnit_and_inv_finOne (Sᵀ * U_1) (by rw [hStU1_entry]; norm_num)
  have hStU1_inv_entry : (Sᵀ * U_1)⁻¹ = Matrix.of (fun _ _ : Fin 1 ↦ (5 / 4 : ℝ)) := by
    rw [hStU1_inv, hStU1_entry]; norm_num
  have hnorm_inv : spectralNorm (Sᵀ * U_1)⁻¹ = 5 / 4 := by
    rw [spectralNorm_finOne, hStU1_inv_entry]; norm_num
  have hThat_min : T_hat.minSingularValue = 1 :=
    isOrthonormalCols_minSingularValue_eq_one
      (Matrix.isOrthonormalCols_one.tailCols (by decide : 1 ≤ 2))
  have hS_ne0 : deimProj U_1 S ≠ 0 := deimProj_ne_zero hStU1_unit
  have hS_ne1 : deimProj U_1 S ≠ 1 := by
    intro h1
    have h11 := congrFun (congrFun h1 1) 1
    rw [deimProj_def, hStU1_inv_entry] at h11
    simp only [U_1, D, U, S, hs, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.of_apply, leadingCols_apply, deimSelectionMatrix_apply, Fin.sum_univ_one] at h11
    norm_num at h11
  have hres : A - deimProj U_1 S * A = Matrix.of ![![0, 0], ![0, 4 / 5], ![0, 0]] := by
    have hAt : A = U * Matrix.diagonal γ := by
      simp [A, D, VanLoanGSVD.gammaMat_def, hDY]
    rw [hAt, deimProj_def, hStU1_inv_entry]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [U_1, D, U, S, hs, γ, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Matrix.of_apply, leadingCols_apply, deimSelectionMatrix_apply,
        Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one] <;> norm_num
  have hnorm_res : spectralNorm (A - deimProj U_1 S * A) = 4 / 5 := by
    rw [hres]
    refine le_antisymm ?_ ?_
    · refine (spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg x))).mp ?_
      rw [mul_pow, norm_toEuclideanLin_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_nonneg (x 0)]
    · have hle := le_spectralNorm_sq_of_witness (M := Matrix.of ![![0, 0], ![0, 4 / 5], ![0, 0]])
        (c := (4 / 5) ^ 2) (EuclideanSpace.single 1 (1 : ℝ)) (by simp) (by
          rw [norm_toEuclideanLin_sq_eq, EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_three, EuclideanSpace.single])
      have hnonneg : 0 ≤ spectralNorm (Matrix.of ![![0, 0], ![0, 4 / 5], ![0, 0]]) :=
        spectralNorm_nonneg _
      exact (sq_le_sq₀ (by norm_num) hnonneg).mp hle
  have hlt : spectralNorm (A - deimProj U_1 S * A) <
      D.γ ⟨1, by decide⟩ * T_hat.minSingularValue * spectralNorm (Sᵀ * U_1)⁻¹ := by
    rw [hnorm_res, hThat_min, hnorm_inv]
    change (4 / 5 : ℝ) < (4 / 5 : ℝ) * 1 * (5 / 4)
    norm_num
  exact ⟨hGSVD, hArank, hBrank, Matrix.blockTriangular_one, fun _ ↦ by simp,
    hDY, by rw [hDY, Matrix.mul_one], hU1_orth, hs, hStU1_unit, hS_ne0, hS_ne1,
    hnorm_inv, hThat_min, hnorm_res, hlt⟩

/-- **Counterexample to squared spectral-norm additivity across orthogonal SVD column blocks**:
for `A = diag(2, 1, 1)`, `k = 1`, and `Q₁ = [3/5, 4/5, 0]ᵀ`,
`spectralNorm (A * (1 - Q₁ * Q₁ᵀ)) ^ 2 = 73 / 25 ≠ 89 / 25 = 64 / 25 + 1`, showing strict
inequality in the orthogonal-range split while ordered-thin-SVD and orthonormality hypotheses
hold. -/
theorem errata_sec42_proof_equality_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 1]
    let Q_1 : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![3 / 5], ![4 / 5], ![0]]
    let W_1 : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
    let Z_1 : Matrix (Fin 3) (Fin 1) ℝ := W_1
    let Ψ_1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let W_perp : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0], ![0, 1]]
    let Z_perp : Matrix (Fin 3) (Fin 2) ℝ := W_perp
    let Ψ_perp : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : CompactSVD 3 3 3 := ⟨1, ![2, 1, 1], 1⟩
    Q_1.IsOrthonormalCols ∧ D.IsOrderedThinSVD A ∧
      W_1.IsOrthonormalCols ∧ W_perp.IsOrthonormalCols ∧ W_1ᵀ * W_perp = 0 ∧
      A = W_1 * Ψ_1 * Z_1ᵀ + W_perp * Ψ_perp * Z_perpᵀ ∧
      spectralNorm (A * (1 - Q_1 * Q_1ᵀ)) ^ 2 = 73 / 25 ∧
      spectralNorm (W_1 * Ψ_1 * Z_1ᵀ * (1 - Q_1 * Q_1ᵀ)) ^ 2 = 64 / 25 ∧
      spectralNorm (W_perp * Ψ_perp * Z_perpᵀ * (1 - Q_1 * Q_1ᵀ)) ^ 2 = 1 ∧
      (∑ j : Fin 1, A.singularValue j ^ 2 *
        ‖(1 - Q_1 * Q_1ᵀ).toEuclideanLin (WithLp.toLp 2 (fun i ↦ Z_1 i j))‖ ^ 2) = 64 / 25 ∧
      spectralNorm (A * (1 - Q_1 * Q_1ᵀ)) ^ 2 ≠
        spectralNorm (W_1 * Ψ_1 * Z_1ᵀ * (1 - Q_1 * Q_1ᵀ)) ^ 2 +
          spectralNorm (W_perp * Ψ_perp * Z_perpᵀ * (1 - Q_1 * Q_1ᵀ)) ^ 2 ∧
      spectralNorm (A * (1 - Q_1 * Q_1ᵀ)) ^ 2 ≠
        (∑ j : Fin 1, A.singularValue j ^ 2 *
          ‖(1 - Q_1 * Q_1ᵀ).toEuclideanLin (WithLp.toLp 2 (fun i ↦ Z_1 i j))‖ ^ 2) +
          spectralNorm (W_perp * Ψ_perp * Z_perpᵀ * (1 - Q_1 * Q_1ᵀ)) ^ 2 := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 1]
  let Q_1 : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![3 / 5], ![4 / 5], ![0]]
  let W_1 : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
  let Z_1 : Matrix (Fin 3) (Fin 1) ℝ := W_1
  let Ψ_1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  let W_perp : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0], ![0, 1]]
  let Z_perp : Matrix (Fin 3) (Fin 2) ℝ := W_perp
  let Ψ_perp : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D : CompactSVD 3 3 3 := ⟨1, ![2, 1, 1], 1⟩
  have hQ1 : Q_1.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp only [Q_1, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_three, Matrix.of_apply]
    norm_num
  have hanti : Antitone (![2, 1, 1] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hD : D.IsOrderedThinSVD A := by
    refine ⟨⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one,
      fun i ↦ by fin_cases i <;> norm_num [D], ?_⟩, hanti⟩
    rw [CompactSVD.eval_def]; simp [D, A]
  have hW1 : W_1.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp only [W_1, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_three, Matrix.of_apply]
    norm_num
  have hWp : W_perp.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [W_perp, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Fin.sum_univ_three, Matrix.of_apply] <;> norm_num
  have hW_orth : W_1ᵀ * W_perp = 0 := by
    ext i j; fin_cases i; fin_cases j <;>
      simp only [W_1, W_perp, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
        Fin.sum_univ_three, Matrix.of_apply] <;> norm_num
  have hA_split : A = W_1 * Ψ_1 * Z_1ᵀ + W_perp * Ψ_perp * Z_perpᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [A, W_1, Ψ_1, Z_1, W_perp, Ψ_perp, Z_perp, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.sum_univ_one] <;> norm_num
  have hP_eq : (1 : Matrix (Fin 3) (Fin 3) ℝ) - Q_1 * Q_1ᵀ =
      Matrix.of ![![16 / 25, -12 / 25, 0], ![-12 / 25, 9 / 25, 0], ![0, 0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Q_1, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Fin.sum_univ_one] <;> norm_num
  let M : Matrix (Fin 3) (Fin 3) ℝ := A * (1 - Q_1 * Q_1ᵀ)
  let M_1 : Matrix (Fin 3) (Fin 3) ℝ := W_1 * Ψ_1 * Z_1ᵀ * (1 - Q_1 * Q_1ᵀ)
  let M_perp : Matrix (Fin 3) (Fin 3) ℝ := W_perp * Ψ_perp * Z_perpᵀ * (1 - Q_1 * Q_1ᵀ)
  have hM_eq : M = Matrix.of ![![32 / 25, -24 / 25, 0], ![-12 / 25, 9 / 25, 0], ![0, 0, 1]] := by
    dsimp only [M]; rw [hP_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [A, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
        Fin.sum_univ_three] <;> norm_num
  have hM1_eq : M_1 = Matrix.of ![![32 / 25, -24 / 25, 0], ![0, 0, 0], ![0, 0, 0]] := by
    dsimp only [M_1]; rw [hP_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [W_1, Ψ_1, Z_1, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_three, Fin.sum_univ_one] <;> norm_num
  have hMp_eq : M_perp = Matrix.of ![![0, 0, 0], ![-12 / 25, 9 / 25, 0], ![0, 0, 1]] := by
    dsimp only [M_perp]; rw [hP_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [W_perp, Ψ_perp, Z_perp, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;> norm_num
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4 / 5, -3 / 5, 0]
  have hw_ne : w ≠ 0 := by
    intro hw
    have h0 := congrFun (congrArg WithLp.ofLp hw) 0
    simp [w] at h0
  have hM_sq : spectralNorm M ^ 2 = 73 / 25 := by
    rw [hM_eq]
    refine le_antisymm ?_ ?_
    · refine spectralNorm_sq_le_of_forall (by norm_num) fun x ↦ ?_
      rw [norm_toEuclideanLin_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_nonneg (3 / 5 * x 0 + 4 / 5 * x 1), sq_nonneg (x 2)]
    · refine le_spectralNorm_sq_of_witness w hw_ne ?_
      rw [norm_toEuclideanLin_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [w, Fin.sum_univ_three]
      norm_num
  have hM1_sq : spectralNorm M_1 ^ 2 = 64 / 25 := by
    rw [hM1_eq]
    refine le_antisymm ?_ ?_
    · refine spectralNorm_sq_le_of_forall (by norm_num) fun x ↦ ?_
      rw [norm_toEuclideanLin_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_nonneg (3 / 5 * x 0 + 4 / 5 * x 1), sq_nonneg (x 2)]
    · refine le_spectralNorm_sq_of_witness w hw_ne ?_
      rw [norm_toEuclideanLin_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [w, Fin.sum_univ_three]
      norm_num
  have hMp_sq : spectralNorm M_perp ^ 2 = 1 := by
    rw [hMp_eq]
    refine le_antisymm ?_ ?_
    · refine spectralNorm_sq_le_of_forall zero_le_one fun x ↦ ?_
      rw [norm_toEuclideanLin_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_nonneg (3 / 5 * x 0 + 4 / 5 * x 1)]
    · refine le_spectralNorm_sq_of_witness (EuclideanSpace.single 2 (1 : ℝ)) (by simp) ?_
      rw [norm_toEuclideanLin_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, EuclideanSpace.single]
  have hsv0 : A.singularValue 0 = 2 := by
    rw [singularValue_def, ← hD.singularValues_eq ⟨0, by decide⟩]
    simp [D]
  have hsum_sq : (∑ j : Fin 1, A.singularValue j ^ 2 *
      ‖(1 - Q_1 * Q_1ᵀ).toEuclideanLin (WithLp.toLp 2 (fun i ↦ Z_1 i j))‖ ^ 2) = 64 / 25 := by
    rw [Fin.sum_univ_one, Fin.val_zero, hsv0, norm_toEuclideanLin_sq_eq, hP_eq]
    simp [Z_1, W_1, Fin.sum_univ_three]
    norm_num
  have hne1 : spectralNorm M ^ 2 ≠ spectralNorm M_1 ^ 2 + spectralNorm M_perp ^ 2 := by
    rw [hM_sq, hM1_sq, hMp_sq]; norm_num
  have hne2 : spectralNorm M ^ 2 ≠ (∑ j : Fin 1, A.singularValue j ^ 2 *
      ‖(1 - Q_1 * Q_1ᵀ).toEuclideanLin (WithLp.toLp 2 (fun i ↦ Z_1 i j))‖ ^ 2) +
      spectralNorm M_perp ^ 2 := by
    rw [hM_sq, hsum_sq, hMp_sq]; norm_num
  exact ⟨hQ1, hD, hW1, hWp, hW_orth, hA_split, hM_sq, hM1_sq, hMp_sq, hsum_sq, hne1, hne2⟩

/-- **Counterexample to joint spectral 2-norm optimality of `curMiddleMatrix`**: on
`A = ![![1, 1], ![2, 0]]` with `p = s = ![0]`, `C = A * P` and `R = Sᵀ * A` have full rank `1`,
the Frobenius-optimal middle matrix is `M_opt = curMiddleMatrix A C R = [3 / 5]`, yet `M' = [1 / 2]`
achieves strictly smaller spectral 2-norm error:
`spectralNorm (A - C * M' * R) ≤ √2 < √(52 / 25) ≤ spectralNorm (A - C * M_opt * R)`. -/
theorem errata_middle_spectral_norm_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![2, 0]]
    let p : Fin 1 → Fin 2 := fun _ ↦ 0
    let s : Fin 1 → Fin 2 := fun _ ↦ 0
    let C : Matrix (Fin 2) (Fin 1) ℝ := A * deimSelectionMatrix p
    let R : Matrix (Fin 1) (Fin 2) ℝ := (deimSelectionMatrix s)ᵀ * A
    let M_opt : Matrix (Fin 1) (Fin 1) ℝ := curMiddleMatrix A C R
    let M' : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    A.rank = 2 ∧ C.rank = 1 ∧ R.rank = 1 ∧
      M_opt = Matrix.of (fun _ _ ↦ (3 / 5 : ℝ)) ∧
      spectralNorm (A - C * M' * R) ≤ Real.sqrt 2 ∧
      Real.sqrt (52 / 25) ≤ spectralNorm (A - C * M_opt * R) ∧
      spectralNorm (A - C * M' * R) < spectralNorm (A - C * M_opt * R) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![2, 0]]
  let p : Fin 1 → Fin 2 := fun _ ↦ 0
  let s : Fin 1 → Fin 2 := fun _ ↦ 0
  let C : Matrix (Fin 2) (Fin 1) ℝ := A * deimSelectionMatrix p
  let R : Matrix (Fin 1) (Fin 2) ℝ := (deimSelectionMatrix s)ᵀ * A
  let M_opt : Matrix (Fin 1) (Fin 1) ℝ := curMiddleMatrix A C R
  let M' : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  have hC_eq : C = Matrix.of ![![1], ![2]] := by
    rw [show C = A * deimSelectionMatrix p from rfl, mul_deimSelectionMatrix_eq_submatrix]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, p]
  have hR_eq : R = Matrix.of ![![1, 1]] := by
    rw [show R = (deimSelectionMatrix s)ᵀ * A from rfl, transpose_deimSelectionMatrix_mul]
    ext i j; fin_cases i; fin_cases j <;> simp [A, s]
  have hA_inj : Function.Injective A.mulVec := fun x y hxy ↦ by
    have h0 := congrFun hxy 0
    have h1 := congrFun hxy 1
    simp only [A, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hxy0 : x 0 = y 0 := by linarith
    have hxy1 : x 1 = y 1 := by linarith
    ext i; fin_cases i
    · exact hxy0
    · exact hxy1
  have hArank : A.rank = 2 := rank_eq_card_of_mulVec_inj hA_inj
  have hC_inj : Function.Injective C.mulVec := fun x y hxy ↦ by
    ext i; fin_cases i; change x 0 = y 0
    have h0 := congrFun hxy 0
    simpa [hC_eq, mulVec, dotProduct] using h0
  have hR_inj : Function.Injective R.vecMul := fun x y hxy ↦ by
    ext i; fin_cases i; change x 0 = y 0
    have h0 := congrFun hxy 0
    simpa [hR_eq, vecMul, dotProduct] using h0
  have hCrank : C.rank = 1 := rank_eq_card_of_mulVec_inj hC_inj
  have hRrank : R.rank = 1 := by
    rw [← Matrix.rank_transpose]
    refine rank_eq_card_of_mulVec_inj fun x y hxy ↦ hR_inj ?_
    ext j; simpa [vecMul, mulVec, dotProduct, mul_comm] using congrFun hxy j
  have hCtC_entry : (Cᵀ * C) 0 0 = 5 := by
    rw [hC_eq]; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hRRt_entry : (R * Rᵀ) 0 0 = 2 := by
    rw [hR_eq]; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hCtC_inv : (Cᵀ * C)⁻¹ = Matrix.of (fun _ _ : Fin 1 ↦ (1 / 5 : ℝ)) := by
    rw [(isUnit_and_inv_finOne (Cᵀ * C) (by rw [hCtC_entry]; norm_num)).2, hCtC_entry]
    norm_num
  have hRRt_inv : (R * Rᵀ)⁻¹ = Matrix.of (fun _ _ : Fin 1 ↦ (1 / 2 : ℝ)) := by
    rw [(isUnit_and_inv_finOne (R * Rᵀ) (by rw [hRRt_entry]; norm_num)).2, hRRt_entry]
    norm_num
  have hMopt : M_opt = Matrix.of (fun _ _ ↦ (3 / 5 : ℝ)) := by
    dsimp only [M_opt]
    rw [curMiddleMatrix_eq_gram_inv A hC_inj hR_inj, hCtC_inv, hRRt_inv, hC_eq, hR_eq]
    ext i j; fin_cases i; fin_cases j
    simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num
  have hE'_eq : A - C * M' * R = Matrix.of ![![1 / 2, 1 / 2], ![1, -1]] := by
    rw [hC_eq, hR_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [A, M', Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
        Fin.sum_univ_one] <;> norm_num
  have hEopt_eq : A - C * M_opt * R = Matrix.of ![![2 / 5, 2 / 5], ![4 / 5, -6 / 5]] := by
    rw [hMopt, hC_eq, hR_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [A, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
        Fin.sum_univ_one] <;> norm_num
  have hM'_ub : spectralNorm (A - C * M' * R) ≤ Real.sqrt 2 := by
    rw [hE'_eq]
    refine Real.le_sqrt_of_sq_le (spectralNorm_sq_le_of_forall (by norm_num) fun x ↦ ?_)
    rw [norm_toEuclideanLin_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 + x 1)]
  have hMopt_lb : Real.sqrt (52 / 25) ≤ spectralNorm (A - C * M_opt * R) := by
    rw [hEopt_eq]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 2]
    have hv_ne : v ≠ 0 := by
      intro hv
      have h0 := congrFun (congrArg WithLp.ofLp hv) 0
      simp [v] at h0
    refine Real.sqrt_le_iff.mpr ⟨spectralNorm_nonneg _, le_spectralNorm_sq_of_witness v hv_ne ?_⟩
    rw [norm_toEuclideanLin_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [v, Fin.sum_univ_two]
    norm_num
  have hsqrt_lt : Real.sqrt 2 < Real.sqrt (52 / 25) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hArank, hCrank, hRrank, hMopt, hM'_ub, hMopt_lb,
    (hM'_ub.trans_lt hsqrt_lt).trans_le hMopt_lb⟩

private lemma pp3_repeated_gsvd_props
    {U : Matrix (Fin 3) (Fin 3) ℝ} (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := U * Matrix.diagonal ![2, 2, 1] * Uᵀ
    let xvec : Fin 3 → ℝ := ![1 / Real.sqrt 5, 1 / Real.sqrt 5, 1 / Real.sqrt 2]
    let yvec : Fin 3 → ℝ := ![Real.sqrt 5, Real.sqrt 5, Real.sqrt 2]
    let γ : Fin 3 → ℝ := ![2 / Real.sqrt 5, 2 / Real.sqrt 5, 1 / Real.sqrt 2]
    let σ : Fin 3 → ℝ := ![1 / Real.sqrt 5, 1 / Real.sqrt 5, 1 / Real.sqrt 2]
    let D : VanLoanGSVD 3 3 3 := ⟨U, U, U * Matrix.diagonal xvec, γ, σ⟩
    D.IsGSVD A 1 ∧ D.Y = U * Matrix.diagonal yvec ∧ A.rank = 3 := by
  intro A xvec yvec γ σ D
  let X : Matrix (Fin 3) (Fin 3) ℝ := U * Matrix.diagonal xvec
  let Y₀ : Matrix (Fin 3) (Fin 3) ℝ := U * Matrix.diagonal yvec
  have h5_pos : (0 : ℝ) < Real.sqrt 5 := by positivity
  have h2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h5_ne : Real.sqrt 5 ≠ 0 := h5_pos.ne'
  have h2_ne : Real.sqrt 2 ≠ 0 := h2_pos.ne'
  have hxy_diag : Matrix.diagonal xvec * Matrix.diagonal yvec = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i; fin_cases i <;> simp [xvec, yvec, h5_ne, h2_ne]
  have hyx_diag : Matrix.diagonal yvec * Matrix.diagonal xvec = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i; fin_cases i <;> simp [xvec, yvec, h5_ne, h2_ne]
  have hXY₀ : X * Y₀ᵀ = 1 := by
    calc X * Y₀ᵀ = U * (Matrix.diagonal xvec * Matrix.diagonal yvec) * Uᵀ := by
          simp only [X, Y₀, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hxy_diag, Matrix.mul_one, hUUt]
  have hY₀X : Y₀ᵀ * X = 1 := by
    calc Y₀ᵀ * X = Matrix.diagonal yvec * (Uᵀ * U) * Matrix.diagonal xvec := by
          simp only [X, Y₀, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hUtU, Matrix.mul_one, hyx_diag]
  have hX_unit : IsUnit X := ⟨⟨X, Y₀ᵀ, hXY₀, hY₀X⟩, rfl⟩
  have hDY_t : D.Yᵀ = Y₀ᵀ := by
    rw [VanLoanGSVD.transpose_Y]; exact Matrix.inv_eq_right_inv hXY₀
  have hDY : D.Y = Y₀ := by
    have ht := congrArg Matrix.transpose hDY_t; rwa [Matrix.transpose_transpose] at ht
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hγ0_le : 2 / Real.sqrt 5 ≤ 1 := (div_le_one h5_pos).mpr <| by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hσ0_le : 1 / Real.sqrt 5 ≤ 1 := (div_le_one h5_pos).mpr <| by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have h12_le : 1 / Real.sqrt 2 ≤ 1 := (div_le_one h2_pos).mpr <| by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hγ_lt : 1 / Real.sqrt 2 < 2 / Real.sqrt 5 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp <| by
      rw [div_pow, div_pow, one_pow, hsq2, hsq5]; norm_num
  have hσ_lt : 1 / Real.sqrt 5 < 1 / Real.sqrt 2 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp <| by
      rw [div_pow, div_pow, one_pow, hsq5, hsq2]; norm_num
  have hγ_b : ∀ i, 0 ≤ γ i ∧ γ i ≤ 1 := fun i ↦ by
    fin_cases i
    · exact ⟨by change 0 ≤ 2 / Real.sqrt 5; positivity, hγ0_le⟩
    · exact ⟨by change 0 ≤ 2 / Real.sqrt 5; positivity, hγ0_le⟩
    · exact ⟨by change 0 ≤ 1 / Real.sqrt 2; positivity, h12_le⟩
  have hσ_b : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1 := fun i ↦ by
    fin_cases i
    · exact ⟨by change 0 ≤ 1 / Real.sqrt 5; positivity, hσ0_le⟩
    · exact ⟨by change 0 ≤ 1 / Real.sqrt 5; positivity, hσ0_le⟩
    · exact ⟨by change 0 ≤ 1 / Real.sqrt 2; positivity, h12_le⟩
  have hgs : ∀ i, γ i ^ 2 + σ i ^ 2 = 1 := fun i ↦ by
    fin_cases i
    · change (2 / Real.sqrt 5) ^ 2 + (1 / Real.sqrt 5) ^ 2 = 1
      rw [div_pow, div_pow, one_pow, hsq5]; norm_num
    · change (2 / Real.sqrt 5) ^ 2 + (1 / Real.sqrt 5) ^ 2 = 1
      rw [div_pow, div_pow, one_pow, hsq5]; norm_num
    · change (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1
      rw [div_pow, one_pow, hsq2]; norm_num
  have hγ_anti : Antitone γ := fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
    have h : i ≤ j := Fin.mk_le_mk.mp hij; dsimp only [γ]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      first | exact le_rfl | exact hγ_lt.le | omega
  have hσ_mono : Monotone σ := fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
    have h : i ≤ j := Fin.mk_le_mk.mp hij; dsimp only [σ]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      first | exact le_rfl | exact hσ_lt.le | omega
  have hA_eq : A = D.U * D.gammaMat * D.Yᵀ := by
    rw [hDY_t]
    have hd : Matrix.diagonal γ * Matrix.diagonal yvec = Matrix.diagonal ![2, 2, 1] := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; fin_cases i <;> simp [γ, yvec, h5_ne, h2_ne]
    calc A = U * (Matrix.diagonal γ * Matrix.diagonal yvec) * Uᵀ := by rw [hd]
      _ = D.U * D.gammaMat * Y₀ᵀ := by
          simp only [D, VanLoanGSVD.gammaMat_def, Y₀, Matrix.transpose_mul,
            Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hB_eq : (1 : Matrix (Fin 3) (Fin 3) ℝ) = D.V * D.sigmaMat * D.Yᵀ := by
    rw [hDY_t]
    have hd : Matrix.diagonal σ * Matrix.diagonal yvec = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with i; fin_cases i <;> simp [σ, yvec, h5_ne, h2_ne]
    calc (1 : Matrix (Fin 3) (Fin 3) ℝ) = U * 1 * Uᵀ := by rw [Matrix.mul_one, hUUt]
      _ = U * (Matrix.diagonal σ * Matrix.diagonal yvec) * Uᵀ := by rw [hd]
      _ = D.V * D.sigmaMat * Y₀ᵀ := by
          simp only [D, VanLoanGSVD.sigmaMat_def, Y₀, Matrix.transpose_mul,
            Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hGSVD : D.IsGSVD A 1 :=
    ⟨(Matrix.isOrthonormalCols_iff).mpr hUtU, (Matrix.isOrthonormalCols_iff).mpr hUtU,
      hX_unit, hγ_b, hσ_b, hgs, hγ_anti, hσ_mono, hA_eq, hB_eq⟩
  have hArank : A.rank = 3 := hGSVD.rank_left_eq_iff_forall_gamma_pos.mpr fun i ↦ by
    fin_cases i
    · change 0 < 2 / Real.sqrt 5; positivity
    · change 0 < 2 / Real.sqrt 5; positivity
    · change 0 < 1 / Real.sqrt 2; positivity
  exact ⟨hGSVD, hDY, hArank⟩

/-- **Counterexample to DEIM index coincidence under repeated top-`k` singular values**: for
`m = d = n = 3`, `k = 2`, `B = 1`, and `A = U * diag(2, 2, 1) * Uᵀ` satisfying `A.rank = 3`,
`B.rank = 3`, and the strict spectral gap `A.singularValue 1 = 2 ≠ 1 = A.singularValue 2`, the
GSVD `D` using `U` selects `sA_gcur = ![0, 2]` and `p_gcur = ![0, 2]`, whereas the ordered thin
SVD `S = ⟨W, ![2, 2, 1], W⟩` selects `s_cur = ![1, 0]` and `p_cur = ![1, 0]`, yielding strictly
different index tuples, index ranges, and selected column matrices `C_cur ≠ C_gcur`. -/
theorem errata_pp3_repeated_singular_values_counterexample :
    let U : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![4 / 5, -9 / 25, 12 / 25], ![3 / 5, 12 / 25, -16 / 25], ![0, 20 / 25, 15 / 25]]
    let W : Matrix (Fin 3) (Fin 3) ℝ :=
      U * Matrix.of ![![3 / 5, 4 / 5, 0], ![4 / 5, -3 / 5, 0], ![0, 0, 1]]
    let A : Matrix (Fin 3) (Fin 3) ℝ := U * Matrix.diagonal ![2, 2, 1] * Uᵀ
    let γ : Fin 3 → ℝ := ![2 / Real.sqrt 5, 2 / Real.sqrt 5, 1 / Real.sqrt 2]
    let σ : Fin 3 → ℝ := ![1 / Real.sqrt 5, 1 / Real.sqrt 5, 1 / Real.sqrt 2]
    let X : Matrix (Fin 3) (Fin 3) ℝ :=
      U * Matrix.diagonal ![1 / Real.sqrt 5, 1 / Real.sqrt 5, 1 / Real.sqrt 2]
    let D : VanLoanGSVD 3 3 3 := ⟨U, U, X, γ, σ⟩
    let S : CompactSVD 3 3 3 := ⟨W, ![2, 2, 1], W⟩
    let sA_gcur : Fin 2 → Fin 3 := deimDetIndices (leadingCols (by decide : 2 ≤ 3) D.U)
    let p_gcur : Fin 2 → Fin 3 := deimDetIndices (leadingCols (by decide : 2 ≤ 3) D.Y)
    let s_cur : Fin 2 → Fin 3 := deimDetIndices (leadingCols (by decide : 2 ≤ 3) S.U)
    let p_cur : Fin 2 → Fin 3 := deimDetIndices (leadingCols (by decide : 2 ≤ 3) S.V)
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Wᵀ * W = 1 ∧ W * Wᵀ = 1 ∧
      A = W * Matrix.diagonal ![2, 2, 1] * Wᵀ ∧
      A.rank = 3 ∧ (1 : Matrix (Fin 3) (Fin 3) ℝ).rank = 3 ∧
      A.singularValue 0 = 2 ∧ A.singularValue 1 = 2 ∧ A.singularValue 2 = 1 ∧
      A.singularValue 1 ≠ A.singularValue 2 ∧
      D.IsGSVD A 1 ∧ D.Y = U * Matrix.diagonal ![Real.sqrt 5, Real.sqrt 5, Real.sqrt 2] ∧
      S.IsOrderedThinSVD A ∧
      S.IsOrderedThinSVD (A * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹) ∧
      sA_gcur = ![0, 2] ∧ p_gcur = ![0, 2] ∧
      s_cur = ![1, 0] ∧ p_cur = ![1, 0] ∧
      s_cur ≠ sA_gcur ∧
      Set.range s_cur ≠ Set.range sA_gcur ∧
      A * deimSelectionMatrix p_cur ≠ A * deimSelectionMatrix p_gcur := by
  dsimp only
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![4 / 5, -9 / 25, 12 / 25], ![3 / 5, 12 / 25, -16 / 25], ![0, 20 / 25, 15 / 25]]
  let Qrot : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![3 / 5, 4 / 5, 0], ![4 / 5, -3 / 5, 0], ![0, 0, 1]]
  let W : Matrix (Fin 3) (Fin 3) ℝ := U * Qrot
  let A : Matrix (Fin 3) (Fin 3) ℝ := U * Matrix.diagonal ![2, 2, 1] * Uᵀ
  let xvec : Fin 3 → ℝ := ![1 / Real.sqrt 5, 1 / Real.sqrt 5, 1 / Real.sqrt 2]
  let yvec : Fin 3 → ℝ := ![Real.sqrt 5, Real.sqrt 5, Real.sqrt 2]
  let γ : Fin 3 → ℝ := ![2 / Real.sqrt 5, 2 / Real.sqrt 5, 1 / Real.sqrt 2]
  let σ : Fin 3 → ℝ := ![1 / Real.sqrt 5, 1 / Real.sqrt 5, 1 / Real.sqrt 2]
  let X : Matrix (Fin 3) (Fin 3) ℝ := U * Matrix.diagonal xvec
  let D : VanLoanGSVD 3 3 3 := ⟨U, U, X, γ, σ⟩
  let S : CompactSVD 3 3 3 := ⟨W, ![2, 2, 1], W⟩
  let sA_gcur : Fin 2 → Fin 3 := deimDetIndices (leadingCols (by decide : 2 ≤ 3) D.U)
  let p_gcur : Fin 2 → Fin 3 := deimDetIndices (leadingCols (by decide : 2 ≤ 3) D.Y)
  let s_cur : Fin 2 → Fin 3 := deimDetIndices (leadingCols (by decide : 2 ≤ 3) S.U)
  let p_cur : Fin 2 → Fin 3 := deimDetIndices (leadingCols (by decide : 2 ≤ 3) S.V)
  have hUtU : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Matrix.of_apply, Fin.sum_univ_three] <;> norm_num
  have hUUt : U * Uᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Matrix.of_apply, Fin.sum_univ_three] <;> norm_num
  have hQtQ : Qrotᵀ * Qrot = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Qrot, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Matrix.of_apply, Fin.sum_univ_three] <;> norm_num
  have hQQt : Qrot * Qrotᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Qrot, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Matrix.of_apply, Fin.sum_univ_three] <;> norm_num
  have hWtW : Wᵀ * W = 1 := by
    calc Wᵀ * W = Qrotᵀ * (Uᵀ * U) * Qrot := by
          simp only [W, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUtU, Matrix.mul_one, hQtQ]
  have hWWt : W * Wᵀ = 1 := by
    calc W * Wᵀ = U * (Qrot * Qrotᵀ) * Uᵀ := by
          simp only [W, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hQQt, Matrix.mul_one, hUUt]
  have hQdiag : Qrot * Matrix.diagonal ![2, 2, 1] * Qrotᵀ = Matrix.diagonal ![2, 2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Qrot, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Fin.sum_univ_three] <;> norm_num
  have hAW : A = W * Matrix.diagonal ![2, 2, 1] * Wᵀ := by
    calc A = U * (Qrot * Matrix.diagonal ![2, 2, 1] * Qrotᵀ) * Uᵀ := by rw [hQdiag]
      _ = W * Matrix.diagonal ![2, 2, 1] * Wᵀ := by
          simp only [W, Matrix.transpose_mul, Matrix.mul_assoc]
  have hantiS : Antitone (![2, 2, 1] : Fin 3 → ℝ) := fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
    have h : i ≤ j := Fin.mk_le_mk.mp hij
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      first | (norm_num; done) | omega
  have hS : S.IsOrderedThinSVD A := by
    refine ⟨⟨(Matrix.isOrthonormalCols_iff).mpr hWtW, (Matrix.isOrthonormalCols_iff).mpr hWtW,
      fun i ↦ by fin_cases i <;> norm_num [S], ?_⟩, hantiS⟩
    rw [CompactSVD.eval_def]; exact hAW
  have hSinv : S.IsOrderedThinSVD (A * (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹) := by
    simpa only [inv_one, Matrix.mul_one] using hS
  have hsv0 : A.singularValue 0 = 2 := by
    rw [singularValue_def, ← hS.singularValues_eq ⟨0, by decide⟩]; rfl
  have hsv1 : A.singularValue 1 = 2 := by
    rw [singularValue_def, ← hS.singularValues_eq ⟨1, by decide⟩]; rfl
  have hsv2 : A.singularValue 2 = 1 := by
    rw [singularValue_def, ← hS.singularValues_eq ⟨2, by decide⟩]; rfl
  have hsv_ne : A.singularValue 1 ≠ A.singularValue 2 := by rw [hsv1, hsv2]; norm_num
  obtain ⟨hGSVD, hDY, hArank⟩ := pp3_repeated_gsvd_props hUtU hUUt
  have hBrank : (1 : Matrix (Fin 3) (Fin 3) ℝ).rank = 3 := by
    simpa only [Fintype.card_fin] using Matrix.rank_one (R := ℝ) (n := Fin 3)
  have h5_ne : Real.sqrt 5 ≠ 0 := by positivity
  have hsA_gcur : sA_gcur = ![0, 2] := by
    refine deimDetIndices_finThree_two_eq (leadingCols (by decide : 2 ≤ 3) D.U) 0 2
      (fun k hk ↦ ?_) (by simp only [D, U, leadingCols_apply]; norm_num) (fun k hk ↦ ?_)
    · fin_cases k
      · exact absurd rfl hk
      · simp only [D, U, leadingCols_apply]; norm_num
      · simp only [D, U, leadingCols_apply]; norm_num
    · fin_cases k
      · simp only [D, U, leadingCols_apply]; norm_num
      · simp only [D, U, leadingCols_apply]; norm_num
      · exact absurd rfl hk
  have hp_gcur : p_gcur = ![0, 2] := by
    have hU2_orth : (leadingCols (by decide : 2 ≤ 3) U).IsOrthonormalCols :=
      ((Matrix.isOrthonormalCols_iff).mpr hUtU).leadingCols (by decide : 2 ≤ 3)
    have hU2_li : LinearIndependent ℝ (leadingCols (by decide : 2 ≤ 3) U).col :=
      Matrix.mulVec_injective_iff.mp hU2_orth.mulVec_injective
    have hDY2 : leadingCols (by decide : 2 ≤ 3) D.Y =
        leadingCols (by decide : 2 ≤ 3) U * Matrix.diagonal (fun _ : Fin 2 ↦ Real.sqrt 5) := by
      rw [hDY]
      ext i j; fin_cases j <;> simp [leadingCols_apply, Matrix.mul_diagonal]
    dsimp only [p_gcur]
    rw [hDY2, deimDetIndices_mul_diagonal hU2_li (fun _ ↦ h5_ne)]
    exact hsA_gcur
  have hW_val : W = Matrix.of
      ![![24 / 125, 107 / 125, 12 / 25], ![93 / 125, 24 / 125, -16 / 25],
        ![16 / 25, -12 / 25, 3 / 5]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [W, U, Qrot, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three] <;> norm_num
  have hs_cur : s_cur = ![1, 0] := by
    refine deimDetIndices_finThree_two_eq (leadingCols (by decide : 2 ≤ 3) S.U) 1 0
      (fun k hk ↦ ?_) (by simp only [S, hW_val, leadingCols_apply]; norm_num) (fun k hk ↦ ?_)
    · fin_cases k
      · simp only [S, hW_val, leadingCols_apply]; norm_num
      · exact absurd rfl hk
      · simp only [S, hW_val, leadingCols_apply]; norm_num
    · fin_cases k
      · exact absurd rfl hk
      · simp only [S, hW_val, leadingCols_apply]; norm_num
      · simp only [S, hW_val, leadingCols_apply]; norm_num
  have hp_cur : p_cur = ![1, 0] := hs_cur
  have hne_idx : s_cur ≠ sA_gcur := by
    intro h0; have h00 := congrFun h0 0; rw [hs_cur, hsA_gcur] at h00; norm_num at h00
  have hne_range : Set.range s_cur ≠ Set.range sA_gcur := by
    intro hr
    have hmem : (2 : Fin 3) ∈ Set.range s_cur := hr ▸ ⟨1, by rw [hsA_gcur]; rfl⟩
    obtain ⟨j, hj⟩ := hmem; rw [hs_cur] at hj; fin_cases j <;> simp at hj
  have hne_col : A * deimSelectionMatrix p_cur ≠ A * deimSelectionMatrix p_gcur := by
    intro hcol
    have h00 := congrFun (congrFun hcol 0) 0
    rw [mul_deimSelectionMatrix_eq_submatrix, mul_deimSelectionMatrix_eq_submatrix,
      hp_cur, hp_gcur] at h00
    simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero] at h00
    simp only [A, U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Matrix.of_apply, Fin.sum_univ_three] at h00
    norm_num at h00
  exact ⟨hUtU, hUUt, hWtW, hWWt, hAW, hArank, hBrank, hsv0, hsv1, hsv2, hsv_ne,
    hGSVD, hDY, hS, hSinv, hsA_gcur, hp_gcur, hs_cur, hp_cur, hne_idx, hne_range, hne_col⟩

end Papers.arxiv_2107_03126

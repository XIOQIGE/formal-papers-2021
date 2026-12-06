module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan M. Nguyen, Vai Suliafu, Stanley J.
   Osher, Long Chen, Bao Wang, "FMMformer: Efficient and Flexible Transformer via Decomposed
   Near-field and Far-field Attention", arXiv:2108.02347 (v1), https://arxiv.org/abs/2108.02347.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_02347.Defs
import Papers.arxiv_2108_02347.MultipoleApprox
import Mathlib.Tactic

/-!
# Numerical Rank, Relative Numerical Rank, and Semiseparable Structure (`arXiv:2108.02347v1`)

This module formalizes the numerical `τ`-rank, scale-free relative numerical `ε`-rank
(`ε ‖K‖₂` threshold), and semiseparable / banded-plus-low-rank off-band rank bounds of Section 2.1
of Tan M. Nguyen, Vai Suliafu, Stanley J. Osher, Long Chen, and Bao Wang, *FMMformer: Efficient
and Flexible Transformer via Decomposed Near-field and Far-field Attention* (`arXiv:2108.02347v1`),
under standard Lean axioms.

## Main declarations

- `numericalRank_indexBlockSubmatrix_le_of_bound`,
  `AreWellSeparated.exists_numericalRank_indexBlockSubmatrix_le`: absolute `Matrix.numericalRank τ`
  bounds on well-separated kernel blocks under a uniform magnitude bound.
- `relativeNumericalRank_indexBlockSubmatrix_le`,
  `relativeNumericalRank_indexBlockSubmatrix_scalar_le`,
  `AreWellSeparated.exists_relativeNumericalRank_indexBlockSubmatrix_le`: scale-free
  `relativeNumericalRank ε` bounds with threshold `ε ‖K‖₂` (no `M_bound` needed).
- `isDiagPlusSemiseparable_bandedPlusFeatureOuterSum_of_isBanded_zero`,
  `rank_submatrix_bandedPlusFeatureOuterSum_le`,
  `rank_indexBlockSubmatrix_bandedPlusFeatureOuterSum_le`: diagonal-plus-semiseparable and
  off-band rank bounds for `D_mat + ∑_{l=1}^r φ_l(Q) φ_l(K)ᵀ`.

## Source correspondence

`main.tex` (`arXiv:2108.02347v1`), lines `338-370` (`Definition 2` and relative `ε`-rank).
-/

public section

namespace Papers.arxiv_2108_02347

open Matrix

/-! ### Numerical `τ`-Rank and Scale-Free Relative Numerical `ε`-Rank Bounds -/

open scoped Matrix.Norms.L2Operator in
private theorem l2_opNorm_le_of_entrywise {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (E : Matrix m n ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hE : ∀ i j, |E i j| ≤ ε) :
    ‖E‖ ≤ Real.sqrt (Fintype.card m * Fintype.card n) * ε := by
  set T := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap E
  rw [Matrix.l2_opNorm_def]; refine T.opNorm_le_bound (by positivity) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hTx : ‖T x‖ ^ 2 = ∑ i : m, (∑ j : n, E i j * x j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [T, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hx_sq : ∑ j : n, (x j) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.norm_eq_abs, sq_abs]
  rw [hTx]; calc ∑ i : m, (∑ j : n, E i j * x j) ^ 2
        ≤ ∑ i : m, (∑ j : n, (E i j) ^ 2) * (∑ j : n, (x j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (E i) x
    _ ≤ ∑ _i : m, ((Fintype.card n : ℝ) * ε ^ 2) * ‖x‖ ^ 2 := by
          rw [hx_sq]; refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            ((Finset.sum_le_sum fun j _ ↦ (sq_abs (E i j)) ▸
              pow_le_pow_left₀ (abs_nonneg _) (hE i j) 2).trans_eq (by simp)) (sq_nonneg _)
    _ = (Real.sqrt (Fintype.card m * Fintype.card n) * ε * ‖x‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

open scoped Matrix.Norms.L2Operator in
private theorem abs_entry_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ ‖A‖ := by
  let x : EuclideanSpace ℝ n := (WithLp.equiv 2 (n → ℝ)).symm (Pi.single j 1)
  have hx : ‖x‖ = 1 := by
    have hx_sq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x]
    nlinarith [norm_nonneg x]
  let T := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap A
  have hval : ‖(T x) i‖ ^ 2 = A i j ^ 2 := by
    simp [T, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, x, Pi.single_apply, Real.norm_eq_abs,
      sq_abs]
  have hsq : A i j ^ 2 ≤ ‖T x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← hval]
    exact Finset.single_le_sum (f := fun i' : m ↦ ‖(T x) i'‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  have hle : ‖T x‖ ≤ ‖A‖ := by simpa [Matrix.l2_opNorm_def, T, hx] using T.le_opNorm x
  exact (sq_le_sq.mp (hsq.trans (pow_le_pow_left₀ (norm_nonneg _) hle 2))).trans_eq
    (abs_of_nonneg (norm_nonneg A))

private theorem numericalRank_le_of_entrywise_sub {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {T₁ T₂ : Finset (Fin N)} {p : ℕ} {U : Matrix T₁ (Fin p) ℝ} {V : Matrix T₂ (Fin p) ℝ}
    (hrank : (U * Vᵀ).rank ≤ p) {τ : ℝ} (hτ : 0 < τ)
    (herr : ∀ (i : T₁) (j : T₂), |indexBlockSubmatrix A T₁ T₂ i j - (U * Vᵀ) i j| ≤
      τ / (Real.sqrt (T₁.card * T₂.card) + 1)) :
    (indexBlockSubmatrix A T₁ T₂).numericalRank τ ≤ p := by
  open scoped Matrix.Norms.L2Operator in
  let denom : ℝ := Real.sqrt (T₁.card * T₂.card) + 1; have hdenom_pos : 0 < denom := by positivity
  refine Matrix.numericalRank_le_of_rank_le (Q := U * Vᵀ) hrank ?_
  have hop := l2_opNorm_le_of_entrywise (indexBlockSubmatrix A T₁ T₂ - U * Vᵀ)
    (div_pos hτ hdenom_pos).le herr
  have hcard : Real.sqrt (Fintype.card T₁ * Fintype.card T₂) ≤ denom := by
    simp only [Fintype.card_coe, denom]; linarith
  exact hop.trans <| (mul_le_mul_of_nonneg_right hcard (div_nonneg hτ.le hdenom_pos.le)).trans_eq
    (by field_simp [hdenom_pos.ne'])

private theorem relativeNumericalRank_le_of_entrywise_rel {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {T₁ T₂ : Finset (Fin N)} {p : ℕ} {U : Matrix T₁ (Fin p) ℝ} {V : Matrix T₂ (Fin p) ℝ}
    (hrank : (U * Vᵀ).rank ≤ p) {ε : ℝ} (_hε : 0 < ε)
    (herr : ∀ (i : T₁) (j : T₂), |indexBlockSubmatrix A T₁ T₂ i j - (U * Vᵀ) i j| ≤
      (ε / (Real.sqrt (T₁.card * T₂.card) + 1)) * |indexBlockSubmatrix A T₁ T₂ i j|) :
    relativeNumericalRank ε (indexBlockSubmatrix A T₁ T₂) ≤ p := by
  open scoped Matrix.Norms.L2Operator in
  set K := indexBlockSubmatrix A T₁ T₂
  let denom : ℝ := Real.sqrt (T₁.card * T₂.card) + 1; have hdenom_pos : 0 < denom := by positivity
  rw [relativeNumericalRank_def]
  refine Matrix.numericalRank_le_of_rank_le (Q := U * Vᵀ) hrank ?_
  have hop := l2_opNorm_le_of_entrywise (K - U * Vᵀ) (by positivity : 0 ≤ (ε * ‖K‖) / denom)
    fun i j ↦ (herr i j).trans <|
      (mul_le_mul_of_nonneg_left (abs_entry_le_l2_opNorm K i j) (by positivity)).trans_eq
        (by ring)
  have hcard : Real.sqrt (Fintype.card T₁ * Fintype.card T₂) ≤ denom := by
    simp only [Fintype.card_coe, denom]; linarith
  exact hop.trans <| (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
    (by field_simp [hdenom_pos.ne'])

/-- Numerical `τ`-rank bound on `indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂`. -/
theorem numericalRank_indexBlockSubmatrix_le_of_bound {d : ℕ} {g : ℝ → ℝ} {δ : ℝ} (M_bound : ℝ)
    (hg_smooth : IsSmoothOffZero g) (hg_mul : IsPosMultiplicativeKernel g)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {N : ℕ} {q k : Fin N → EuclideanSpace ℝ (Fin d)} {T₁ T₂ : Finset (Fin N)}
      {kStar : EuclideanSpace ℝ (Fin d)}, IsWellSeparatedWith q k T₁ T₂ kStar δ →
      (∀ i ∈ T₁, |g ‖q i - kStar‖| ≤ M_bound) → ∀ {τ : ℝ}, 0 < τ →
      (((indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂).numericalRank τ : ℕ) : ℝ) ≤
        C * (|Real.log (τ / (Real.sqrt (T₁.card * T₂.card) + 1)) / Real.log δ| + 1) ^
          (d + 2) := by
  obtain ⟨C, hC_pos, habs⟩ :=
    exists_lowRank_approx_abs_of_bound (d := d) M_bound hg_smooth hg_mul hδ0 hδ1
  refine ⟨C, hC_pos, fun {N q k T₁ T₂ kStar} hws hM {τ} hτ ↦ ?_⟩
  obtain ⟨p, U, V, hrank, hp_le, herr⟩ := habs hws hM
    (div_pos hτ (by positivity : 0 < Real.sqrt (T₁.card * T₂.card) + 1))
  exact (Nat.cast_le.mpr (numericalRank_le_of_entrywise_sub hrank hτ herr)).trans hp_le

/-- Quantitative `numericalRank` bound for `AreWellSeparated` sets. -/
theorem AreWellSeparated.exists_numericalRank_indexBlockSubmatrix_le {N d : ℕ} {g : ℝ → ℝ}
    {q k : Fin N → EuclideanSpace ℝ (Fin d)} {T₁ T₂ : Finset (Fin N)}
    (hws : AreWellSeparated q k T₁ T₂) (hg_smooth : IsSmoothOffZero g)
    (hg_mul : IsPosMultiplicativeKernel g) :
    ∃ (δ C : ℝ), 0 < δ ∧ δ < 1 ∧ 0 < C ∧
      (∃ kStar : EuclideanSpace ℝ (Fin d), IsWellSeparatedWith q k T₁ T₂ kStar δ) ∧
      ∀ {τ : ℝ}, 0 < τ →
        (((indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂).numericalRank τ : ℕ) : ℝ) ≤
          C * (|Real.log (τ / (Real.sqrt (T₁.card * T₂.card) + 1)) / Real.log δ| + 1) ^
            (d + 2) := by
  rcases areWellSeparated_iff.mp hws with ⟨kStar, δ, hws_δ⟩
  rcases isWellSeparatedWith_iff.mp hws_δ with ⟨hδ0, hδ1, _⟩
  let M_bound : ℝ := ∑ i ∈ T₁, |g ‖q i - kStar‖|
  have hM : ∀ i ∈ T₁, |g ‖q i - kStar‖| ≤ M_bound := fun i hi ↦
    Finset.single_le_sum (f := fun i ↦ |g ‖q i - kStar‖|) (fun _ _ ↦ abs_nonneg _) hi
  obtain ⟨C, hC_pos, hbound⟩ :=
    numericalRank_indexBlockSubmatrix_le_of_bound (d := d) M_bound hg_smooth hg_mul hδ0 hδ1
  exact ⟨δ, C, hδ0, hδ1, hC_pos, ⟨kStar, hws_δ⟩, fun hτ ↦ hbound hws_δ hM hτ⟩

/-- Scale-free relative numerical `ε`-rank bound on
`indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂` (`main.tex` §2.1, `ε ‖K‖₂` threshold). -/
theorem relativeNumericalRank_indexBlockSubmatrix_le {d : ℕ} {g : ℝ → ℝ} {δ : ℝ}
    (hg_smooth : IsSmoothOffZero g) (hg_mul : IsPosMultiplicativeKernel g)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {N : ℕ} {q k : Fin N → EuclideanSpace ℝ (Fin d)} {T₁ T₂ : Finset (Fin N)}
      {kStar : EuclideanSpace ℝ (Fin d)}, IsWellSeparatedWith q k T₁ T₂ kStar δ →
      ∀ {ε : ℝ}, 0 < ε →
      ((relativeNumericalRank ε
          (indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂) : ℕ) : ℝ) ≤
        C * (|Real.log (ε / (Real.sqrt (T₁.card * T₂.card) + 1)) / Real.log δ| + 1) ^
          (d + 2) := by
  obtain ⟨C, hC_pos, hrel⟩ := exists_lowRank_approx_entrywise_rel (d := d) hg_smooth hg_mul hδ0 hδ1
  refine ⟨C, hC_pos, fun {N q k T₁ T₂ kStar} hws {ε} hε ↦ ?_⟩
  obtain ⟨p, U, V, hrank, hp_le, herr⟩ :=
    hrel hws (div_pos hε (by positivity : 0 < Real.sqrt (T₁.card * T₂.card) + 1))
  exact (Nat.cast_le.mpr (relativeNumericalRank_le_of_entrywise_rel hrank hε herr)).trans hp_le

/-- Scale-free one-dimensional relative numerical `ε`-rank bound with exponent `1`. -/
theorem relativeNumericalRank_indexBlockSubmatrix_scalar_le {g : ℝ → ℝ} {δ : ℝ}
    (hg_smooth : IsSmoothOffZero g) (hg_mul : IsPosMultiplicativeKernel g)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ {N : ℕ} {q k : Fin N → EuclideanSpace ℝ (Fin 1)} {T₁ T₂ : Finset (Fin N)}
      {kStar : EuclideanSpace ℝ (Fin 1)}, IsWellSeparatedWith q k T₁ T₂ kStar δ →
      ∀ {ε : ℝ}, 0 < ε →
      ((relativeNumericalRank ε
          (indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂) : ℕ) : ℝ) ≤
        C * (|Real.log (ε / (Real.sqrt (T₁.card * T₂.card) + 1)) / Real.log δ| + 1) := by
  obtain ⟨C, hC_pos, hrel⟩ := exists_lowRank_approx_scalar_entrywise_rel hg_smooth hg_mul hδ0 hδ1
  refine ⟨C, hC_pos, fun {N q k T₁ T₂ kStar} hws {ε} hε ↦ ?_⟩
  obtain ⟨p, U, V, hrank, hp_le, herr⟩ :=
    hrel hws (div_pos hε (by positivity : 0 < Real.sqrt (T₁.card * T₂.card) + 1))
  exact (Nat.cast_le.mpr (relativeNumericalRank_le_of_entrywise_rel hrank hε herr)).trans hp_le

/-- Scale-free relative numerical `ε`-rank bound for `AreWellSeparated` sets. -/
theorem AreWellSeparated.exists_relativeNumericalRank_indexBlockSubmatrix_le {N d : ℕ}
    {g : ℝ → ℝ} {q k : Fin N → EuclideanSpace ℝ (Fin d)} {T₁ T₂ : Finset (Fin N)}
    (hws : AreWellSeparated q k T₁ T₂) (hg_smooth : IsSmoothOffZero g)
    (hg_mul : IsPosMultiplicativeKernel g) :
    ∃ (δ C : ℝ), 0 < δ ∧ δ < 1 ∧ 0 < C ∧
      (∃ kStar : EuclideanSpace ℝ (Fin d), IsWellSeparatedWith q k T₁ T₂ kStar δ) ∧
      ∀ {ε : ℝ}, 0 < ε →
        ((relativeNumericalRank ε
            (indexBlockSubmatrix (distanceKernelMatrix g q k) T₁ T₂) : ℕ) : ℝ) ≤
          C * (|Real.log (ε / (Real.sqrt (T₁.card * T₂.card) + 1)) / Real.log δ| + 1) ^
            (d + 2) := by
  rcases areWellSeparated_iff.mp hws with ⟨kStar, δ, hws_δ⟩
  rcases isWellSeparatedWith_iff.mp hws_δ with ⟨hδ0, hδ1, _⟩
  obtain ⟨C, hC_pos, hbound⟩ :=
    relativeNumericalRank_indexBlockSubmatrix_le (d := d) hg_smooth hg_mul hδ0 hδ1
  exact ⟨δ, C, hδ0, hδ1, hC_pos, ⟨kStar, hws_δ⟩, fun hε ↦ hbound hws_δ hε⟩

/-! ### Semiseparable and Banded-Plus-Low-Rank Structure -/

private theorem sum_vecMulVec_eq_mul_transpose {N r : ℕ} (φQ φK : Fin r → Fin N → ℝ) :
    (∑ l : Fin r, Matrix.vecMulVec (φQ l) (φK l)) =
      (Matrix.of fun i l ↦ φQ l i) * (Matrix.of fun j l ↦ φK l j)ᵀ := by
  ext i j; simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]

/-- When `D_mat` has bandwidth `0`, `bandedPlusFeatureOuterSum D_mat φQ φK` is
`(r, r)`-diagonal-plus-semiseparable. -/
theorem isDiagPlusSemiseparable_bandedPlusFeatureOuterSum_of_isBanded_zero {N r : ℕ}
    {D_mat : Matrix (Fin N) (Fin N) ℝ} (hD : D_mat.IsBanded 0) (φQ φK : Fin r → Fin N → ℝ) :
    (bandedPlusFeatureOuterSum D_mat φQ φK).IsDiagPlusSemiseparable r r := by
  have hdiag : D_mat = Matrix.diagonal D_mat.diag := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 + 0 < j.1 ∨ j.1 + 0 < i.1 := by
        have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega
      rw [Matrix.isBanded_iff.mp hD i j hne, Matrix.diagonal_apply_ne _ hij]
  rw [bandedPlusFeatureOuterSum_def, hdiag, sum_vecMulVec_eq_mul_transpose]
  simpa using (Matrix.isDiagPlusSemiseparable_diagonal D_mat.diag 0 0).add
    (Matrix.isSemiseparable_mul_transpose
      (Matrix.of fun i l ↦ φQ l i) (Matrix.of fun j l ↦ φK l j)).isDiagPlusSemiseparable

/-- Any submatrix of `bandedPlusFeatureOuterSum D_mat φQ φK` strictly outside the half-bandwidth
`k` of `D_mat` has rank at most `r`. -/
theorem rank_submatrix_bandedPlusFeatureOuterSum_le {N r k : ℕ} {ι κ : Type*} [Fintype κ]
    {D_mat : Matrix (Fin N) (Fin N) ℝ} (hD : D_mat.IsBanded k)
    (φQ φK : Fin r → Fin N → ℝ) (rowMap : ι → Fin N) (colMap : κ → Fin N)
    (hout : ∀ a b, (k : ℤ) < |(rowMap a : ℤ) - (colMap b : ℤ)|) :
    ((bandedPlusFeatureOuterSum D_mat φQ φK).submatrix rowMap colMap).rank ≤ r := by
  let U : Matrix (Fin N) (Fin r) ℝ := Matrix.of fun i l ↦ φQ l i
  let V : Matrix (Fin N) (Fin r) ℝ := Matrix.of fun j l ↦ φK l j
  have hsplit : (bandedPlusFeatureOuterSum D_mat φQ φK).submatrix rowMap colMap =
      D_mat.submatrix rowMap colMap + (U * Vᵀ).submatrix rowMap colMap := by
    rw [bandedPlusFeatureOuterSum_def, sum_vecMulVec_eq_mul_transpose]; ext a b; simp [U, V]
  have hD_sub : D_mat.submatrix rowMap colMap = 0 := by
    ext a b; have hdist : (rowMap a).1 + k < (colMap b).1 ∨ (colMap b).1 + k < (rowMap a).1 := by
      rcases lt_abs.mp (hout a b) with h1 | h2 <;> omega
    exact Matrix.isBanded_iff.mp hD (rowMap a) (colMap b) hdist
  have hUV_sub : (U * Vᵀ).submatrix rowMap colMap =
      (U.submatrix rowMap id) * (V.submatrix colMap id)ᵀ := by ext a b; simp [Matrix.mul_apply]
  rw [hsplit, hD_sub, zero_add, hUV_sub]
  exact (Matrix.rank_mul_le_left _ _).trans
    (by simpa using (U.submatrix rowMap id).rank_le_card_width)

/-- Specialization of off-band rank bound to `indexBlockSubmatrix`. -/
theorem rank_indexBlockSubmatrix_bandedPlusFeatureOuterSum_le {N r k : ℕ}
    {D_mat : Matrix (Fin N) (Fin N) ℝ} (hD : D_mat.IsBanded k)
    (φQ φK : Fin r → Fin N → ℝ) (I J : Finset (Fin N))
    (hout : ∀ i ∈ I, ∀ j ∈ J, (k : ℤ) < |(i : ℤ) - (j : ℤ)|) :
    (indexBlockSubmatrix (bandedPlusFeatureOuterSum D_mat φQ φK) I J).rank ≤ r := by
  rw [indexBlockSubmatrix_def]
  exact rank_submatrix_bandedPlusFeatureOuterSum_le hD φQ φK Subtype.val Subtype.val
    fun a b ↦ hout a.1 a.2 b.1 b.2

end Papers.arxiv_2108_02347

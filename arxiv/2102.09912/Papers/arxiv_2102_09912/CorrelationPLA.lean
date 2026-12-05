/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan O. Bauer, "Correlation Based Principal
   Loading Analysis", arXiv:2102.09912 (v1), https://arxiv.org/abs/2102.09912. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09912.PrincipalLoading

/-!
# Correlation-Based PLA and Max-Rescaled Eigenvectors (Sections 5–6)

Formalizes Sections 5 (``) and 6 (``) of
Jan O. Bauer, *"Correlation Based Principal Loading Analysis"* (`arXiv:2102.09912v1`):

1. **Correlation-based PLA (Section 5, ``, ``)**: positive
   diagonal rescaling invariance of `Matrix.covToCorr` (and `ProbabilityTheory.pearsonCorr` under
   affine variable rescaling), preservation of block-diagonal structure and retained correlation
   submatrix, trace identity $\mathrm{tr}(\mathbf{P}_l) / \mathrm{tr}(\mathbf{P}) = \kappa_l / M$,
   and hybrid correlation-covariance PLA `PlaCorAccepts` (using correlation eigenvectors `U` in
   Step 1 and covariance eigenvalues `lam` in Step 2).
2. **Max-entry rescaled eigenvectors (Section 6, ``,
   ``, ``)**: `vecMaxAbs`,
   `rescaledEigenvector` (standardizing eigenvectors so $\max_i \lvert u^{(i)} \rvert = 1$,
   representing `(6.1)` per Section 6 L370), sign and positive-scalar invariance, unit-$\ell^2$
   comparison bounds, `rescaleCols`, `PlaCorScaleAccepts`, and a concrete `Fin 3` positive-definite
   two-block witness demonstrating scale invariance of correlation-based Step 1.

## Main declarations

* `Papers.arxiv_2102_09912.covToCorr_diagonal_conj`,
  `Papers.arxiv_2102_09912.posDef_diagonal_conj`,
  `Papers.arxiv_2102_09912.covToCorr_vecCov_affine_pos`,
  `Papers.arxiv_2102_09912.covToCorr_isBlockDiagMatrix`
* `Papers.arxiv_2102_09912.trace_covToCorr_eq_card`,
  `Papers.arxiv_2102_09912.sum_eigenvalues_covToCorr`,
  `Papers.arxiv_2102_09912.block_trace_covToCorr_eq_card`,
  `Papers.arxiv_2102_09912.pcaExplainedVar_covToCorr_eq_card_div`
* `Papers.arxiv_2102_09912.PlaCorAccepts`,
  `Papers.arxiv_2102_09912.plaCor_stepOne_scale_invariant`,
  `Papers.arxiv_2102_09912.covToCorr_plaRetainedCov`
* `Papers.arxiv_2102_09912.vecMaxAbs`, `Papers.arxiv_2102_09912.rescaledEigenvector`,
  `Papers.arxiv_2102_09912.abs_rescaledEigenvector_smul`,
  `Papers.arxiv_2102_09912.rescaleCols`, `Papers.arxiv_2102_09912.PlaCorScaleAccepts`,
  `Papers.arxiv_2102_09912.isOffBlockSmall_rescaleCols_iff`,
  `Papers.arxiv_2102_09912.plaCorScale_stepOne_scale_invariant`,
  `Papers.arxiv_2102_09912.correlationPla_finThree_witness`

## Source correspondence

`CorrPLA.tex` (`arXiv:2102.09912v1`):
* Section 5 (``, ``): `covToCorr_diagonal_conj`,
  `posDef_diagonal_conj`, `covToCorr_vecCov_affine_pos`, `trace_covToCorr_eq_card`,
  `sum_eigenvalues_covToCorr`, `block_trace_covToCorr_eq_card`,
  `pcaExplainedVar_covToCorr_eq_card_div`, `PlaCorAccepts`,
  `plaCor_stepOne_scale_invariant`, `covToCorr_plaRetainedCov`.
* Section 6 (``, ``,
  ``): `vecMaxAbs`, `rescaledEigenvector`,
  `abs_rescaledEigenvector_smul`, `rescaleCols`, `PlaCorScaleAccepts`,
  `isOffBlockSmall_rescaleCols_iff`, `plaCorScale_stepOne_scale_invariant`,
  `correlationPla_finThree_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_09912

open Matrix MeasureTheory ProbabilityTheory

/-! ### 1. Section 5: PLA Using the Correlation Matrix -/

section CorrelationPLA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Scale invariance of the correlation matrix** (``, Jolliffe & Cadima 2016):
rescaling variables by positive constants $c_i > 0$ via $D = \mathrm{diag}(c)$ leaves
`Matrix.covToCorr` strictly invariant: $\mathrm{covToCorr}(D S D) = \mathrm{covToCorr}(S)$. -/
theorem covToCorr_diagonal_conj (S : Matrix ι ι ℝ) {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    Matrix.covToCorr (Matrix.diagonal c * S * Matrix.diagonal c) = Matrix.covToCorr S := by
  ext i j
  rw [Matrix.covToCorr_apply, Matrix.covToCorr_apply]
  have hij : (Matrix.diagonal c * S * Matrix.diagonal c) i j = c i * S i j * c j := by
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]
  have hii : (Matrix.diagonal c * S * Matrix.diagonal c) i i = c i ^ 2 * S i i := by
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, sq]; ring
  have hjj : (Matrix.diagonal c * S * Matrix.diagonal c) j j = c j ^ 2 * S j j := by
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, sq]; ring
  rw [hij, hii, hjj, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (hc i).le, Real.sqrt_sq (hc j).le]
  have hci : c i ≠ 0 := (hc i).ne'
  have hcj : c j ≠ 0 := (hc j).ne'
  rw [mul_inv, mul_inv]
  calc (c i)⁻¹ * (Real.sqrt (S i i))⁻¹ * (c i * S i j * c j) *
          ((c j)⁻¹ * (Real.sqrt (S j j))⁻¹)
      = (Real.sqrt (S i i))⁻¹ * S i j * (Real.sqrt (S j j))⁻¹ *
          ((c i)⁻¹ * c i) * (c j * (c j)⁻¹) := by ring
    _ = (Real.sqrt (S i i))⁻¹ * S i j * (Real.sqrt (S j j))⁻¹ := by
          simp [hci, hcj]

/-- Positive diagonal congruence preserves strict positive-definiteness of a covariance matrix. -/
theorem posDef_diagonal_conj {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    (Matrix.diagonal c * S * Matrix.diagonal c).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hS ⊢
  obtain ⟨hSymm, hPos⟩ := hS
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.diagonal_conjTranspose, star_trivial, hSymm.eq, Matrix.mul_assoc]
  · have hcx : Matrix.diagonal c *ᵥ x ≠ 0 := by
      intro h0
      apply hx
      ext i
      have hi := congrFun h0 i
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at hi
      exact hi.resolve_left (hc i).ne'
    have hquad : star x ⬝ᵥ ((Matrix.diagonal c * S * Matrix.diagonal c) *ᵥ x) =
        star (Matrix.diagonal c *ᵥ x) ⬝ᵥ (S *ᵥ (Matrix.diagonal c *ᵥ x)) := by
      simp [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, dotProduct, mul_assoc, mul_left_comm]
    rw [hquad]
    exact hPos hcx

/-- Random-vector version of positive affine scale invariance (``): replacing
each variable $X_i$ by $c_i X_i + b_i$ with $c_i > 0$ preserves every entry of the correlation
matrix `Matrix.covToCorr (vecCov P X)`. -/
theorem covToCorr_vecCov_affine_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) {c b : ι → ℝ} (hc : ∀ i, 0 < c i) :
    Matrix.covToCorr (vecCov P (fun ω i ↦ c i * X ω i + b i)) =
      Matrix.covToCorr (vecCov P X) := by
  have hmX : ∀ k, AEMeasurable (fun ω ↦ X ω k) P := fun k ↦ (hX k).aemeasurable
  have hmAff : ∀ k, AEMeasurable (fun ω ↦ c k * X ω k + b k) P := fun k ↦
    ((hX k).const_mul (c k)).aemeasurable.add_const (b k)
  ext i j
  rw [covToCorr_vecCov_apply hmAff, covToCorr_vecCov_apply hmX]
  exact pearsonCorr_affine_pos (hX i) (hX j) (hc i) (hc j) (b i) (b j)

/-- A block-diagonal covariance matrix induces a block-diagonal correlation matrix
(`covToCorr S`) with respect to the same block partition `blockOf`. -/
theorem covToCorr_isBlockDiagMatrix {κ : Type*} {S : Matrix ι ι ℝ} {blockOf : ι → κ}
    (hblk : IsBlockDiagMatrix S blockOf) :
    IsBlockDiagMatrix (Matrix.covToCorr S) blockOf := by
  rw [isBlockDiagMatrix_iff] at hblk ⊢
  intro i j hij
  rw [Matrix.covToCorr_apply, hblk i j hij, mul_zero, zero_mul]

/-- Step 3 compatibility (``): the correlation matrix of the retained
covariance submatrix `plaRetainedCov D S` equals the retained principal submatrix of
`covToCorr S`. -/
theorem covToCorr_plaRetainedCov (D : Finset ι) (S : Matrix ι ι ℝ) :
    Matrix.covToCorr (plaRetainedCov D S) = plaRetainedCov D (Matrix.covToCorr S) := by
  ext i j
  simp [Matrix.covToCorr_apply]

/-- Global trace identity (``): for positive-definite `S`,
$\mathrm{tr}(\mathbf{P}) = M$. -/
theorem trace_covToCorr_eq_card {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (Matrix.covToCorr S).trace = (Fintype.card ι : ℝ) := by
  simp only [Matrix.trace, Matrix.diag]
  trans ∑ _i : ι, (1 : ℝ)
  · exact Finset.sum_congr rfl fun i _ ↦ hS.covToCorr_apply_same i
  · simp

/-- Eigenvalue sum identity (``): $\sum_i \omega_i = M$ for any sorted
eigendecomposition of $\mathbf{P} = \mathrm{covToCorr}(S)$. -/
theorem sum_eigenvalues_covToCorr [Preorder ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {om : ι → ℝ} {U : Matrix ι ι ℝ} (heig : IsSortedEigenDecomp (Matrix.covToCorr S) om U) :
    ∑ i, om i = (Fintype.card ι : ℝ) := by
  rw [← trace_eq_sum_of_isSortedEigenDecomp heig, trace_covToCorr_eq_card hS]

/-- Block trace identity (``): for any block `B : Finset ι` on positive-definite
`S`, $\sum_{m \in B} \rho_{mm} = \lvert B \rvert$. -/
theorem block_trace_covToCorr_eq_card {S : Matrix ι ι ℝ} (hS : S.PosDef) (B : Finset ι) :
    ∑ m ∈ B, Matrix.covToCorr S m m = (B.card : ℝ) := by
  trans ∑ _m ∈ B, (1 : ℝ)
  · exact Finset.sum_congr rfl fun m _ ↦ hS.covToCorr_apply_same m
  · simp

/-- Block explained variance collapse for $\mathbf{P}$ (``, L334–338): if `U` is
an orthogonal eigenmatrix of $\mathbf{P} = \mathrm{covToCorr}(S)$ whose `Delta`-columns are
supported inside block `B` (`U b δ = 0` for `δ ∈ Delta, b ∉ B`), then the PCA explained
variance of block `B` computed from $\mathbf{P}$'s eigenvalues equals $\lvert B \rvert / M$,
losing all variance-scale information. -/
theorem pcaExplainedVar_covToCorr_eq_card_div [Preorder ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {om : ι → ℝ} {U : Matrix ι ι ℝ} (heig : IsSortedEigenDecomp (Matrix.covToCorr S) om U)
    {B Delta : Finset ι} (hcard : B.card = Delta.card)
    (hoff : ∀ δ ∈ Delta, ∀ b ∉ B, U b δ = 0) :
    pcaExplainedVar om Delta = (B.card : ℝ) / (Fintype.card ι : ℝ) := by
  obtain ⟨_, _, hpla⟩ := plaExplainedVar_eq_pcaExplainedVar_of_zero heig hcard hoff
  rw [← hpla, plaExplainedVar_eq_blockTrace_div_trace heig,
    block_trace_covToCorr_eq_card hS B, trace_covToCorr_eq_card hS]

/-- **Algorithm 5.1 (``)**: hybrid correlation-covariance PLA uses the
eigenvectors `U` of the correlation matrix $\mathbf{P} = \mathrm{covToCorr}(S)$ to detect block
sparsity (`IsOffBlockSmall U D Delta τ`), while using the eigenvalues `lam` and eigenvectors `V`
of the covariance matrix $S$ to evaluate explained variance
(`plaExplainedVar lam V D Delta ≤ θ`). -/
def PlaCorAccepts (lam : ι → ℝ) (V U : Matrix ι ι ℝ)
    (D Delta : Finset ι) (tau theta : ℝ) : Prop :=
  IsDiscardIndexPair D Delta ∧ IsOffBlockSmall U D Delta tau ∧
    plaExplainedVar lam V D Delta ≤ theta

/-- Definitional expansion of `PlaCorAccepts`. -/
theorem plaCorAccepts_def (lam : ι → ℝ) (V U : Matrix ι ι ℝ)
    (D Delta : Finset ι) (tau theta : ℝ) :
    PlaCorAccepts lam V U D Delta tau theta ↔
      IsDiscardIndexPair D Delta ∧ IsOffBlockSmall U D Delta tau ∧
        plaExplainedVar lam V D Delta ≤ theta := by
  rfl

@[simp, grind =]
theorem plaCorAccepts_iff {lam : ι → ℝ} {V U : Matrix ι ι ℝ}
    {D Delta : Finset ι} {tau theta : ℝ} :
    PlaCorAccepts lam V U D Delta tau theta ↔
      IsDiscardIndexPair D Delta ∧ IsOffBlockSmall U D Delta tau ∧
        plaExplainedVar lam V D Delta ≤ theta := by
  rfl

/-- Scale invariance of Step 1 of Algorithm 5.1: positive diagonal congruence `D * S * D`
(`c_i > 0`) preserves positive-definiteness and leaves `covToCorr` and its sorted
eigendecomposition `(om, U)` invariant. -/
theorem plaCor_stepOne_scale_invariant [Preorder ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {om : ι → ℝ} {U : Matrix ι ι ℝ} (heig : IsSortedEigenDecomp (Matrix.covToCorr S) om U)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    (Matrix.diagonal c * S * Matrix.diagonal c).PosDef ∧
      IsSortedEigenDecomp (Matrix.covToCorr (Matrix.diagonal c * S * Matrix.diagonal c)) om U := by
  refine ⟨posDef_diagonal_conj hS hc, ?_⟩
  rwa [covToCorr_diagonal_conj S hc]

end CorrelationPLA

/-! ### 2. Section 6: Max-Rescaled Eigenvectors and Algorithm 6.1 -/

section RescaledEigenvectors

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum absolute coordinate $\max_i \lvert v^{(i)} \rvert$ of a vector
$v : \iota \to \mathbb{R}$. -/
def vecMaxAbs (v : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ |v i|

/-- Definitional expansion of `vecMaxAbs`. -/
theorem vecMaxAbs_def (v : ι → ℝ) :
    vecMaxAbs v = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |v i| := by
  rfl

/-- Nonnegativity $0 \le \max_i \lvert v^{(i)} \rvert$. -/
theorem vecMaxAbs_nonneg (v : ι → ℝ) : 0 ≤ vecMaxAbs v := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [vecMaxAbs_def]
  exact (abs_nonneg (v i)).trans (Finset.le_sup' (fun k ↦ |v k|) (Finset.mem_univ i))

/-- Coordinate bound $\lvert v^{(i)} \rvert \le \max_k \lvert v^{(k)} \rvert$. -/
theorem abs_le_vecMaxAbs (v : ι → ℝ) (i : ι) : |v i| ≤ vecMaxAbs v := by
  rw [vecMaxAbs_def]
  exact Finset.le_sup' (fun k ↦ |v k|) (Finset.mem_univ i)

/-- Attainment of the maximum absolute entry on a finite nonempty index type. -/
theorem exists_abs_eq_vecMaxAbs (v : ι → ℝ) : ∃ i, |v i| = vecMaxAbs v := by
  rw [vecMaxAbs_def]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ |v k|)
  exact ⟨i, hi.symm⟩

/-- Characterization
$\max_i \lvert v^{(i)} \rvert \le b \iff \forall i, \lvert v^{(i)} \rvert \le b$. -/
theorem vecMaxAbs_le_iff (v : ι → ℝ) (b : ℝ) : vecMaxAbs v ≤ b ↔ ∀ i, |v i| ≤ b := by
  rw [vecMaxAbs_def, Finset.sup'_le_iff]
  simp

/-- Strict bound $\max_i \lvert v^{(i)} \rvert < b \iff \forall i, \lvert v^{(i)} \rvert < b$. -/
theorem vecMaxAbs_lt_iff (v : ι → ℝ) (b : ℝ) : vecMaxAbs v < b ↔ ∀ i, |v i| < b := by
  rw [vecMaxAbs_def, Finset.sup'_lt_iff]
  simp

/-- Strict positivity $0 < \max_i \lvert v^{(i)} \rvert \iff v \neq 0$. -/
theorem vecMaxAbs_pos_iff (v : ι → ℝ) : 0 < vecMaxAbs v ↔ v ≠ 0 := by
  constructor
  · intro h h0
    subst h0
    have hz : vecMaxAbs (0 : ι → ℝ) = 0 := by
      simp [vecMaxAbs_def]
    linarith
  · intro h
    have hex : ∃ i, v i ≠ 0 := by
      by_contra h0
      push Not at h0
      exact h (funext h0)
    obtain ⟨i, hi⟩ := hex
    exact (abs_pos.mpr hi).trans_le (abs_le_vecMaxAbs v i)

/-- Sign invariance of `vecMaxAbs`. -/
@[simp]
theorem vecMaxAbs_neg (v : ι → ℝ) : vecMaxAbs (-v) = vecMaxAbs v := by
  simp [vecMaxAbs_def, abs_neg]

/-- Absolute homogeneity of `vecMaxAbs`. -/
theorem vecMaxAbs_smul (c : ℝ) (v : ι → ℝ) : vecMaxAbs (c • v) = |c| * vecMaxAbs v := by
  refine le_antisymm ?_ ?_
  · rw [vecMaxAbs_le_iff]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_vecMaxAbs v i) (abs_nonneg c)
  · obtain ⟨i, hi⟩ := exists_abs_eq_vecMaxAbs v
    rw [← hi, ← abs_mul]
    simpa [Pi.smul_apply, smul_eq_mul] using abs_le_vecMaxAbs (c • v) i

/-- Max-entry rescaled eigenvector (``, `\cite{JO02}`):
$\mathbf{u} / \max_i \lvert u^{(i)} \rvert$, normalizing the largest coordinate magnitude to $1$. -/
noncomputable def rescaledEigenvector (v : ι → ℝ) : ι → ℝ := (vecMaxAbs v)⁻¹ • v

/-- Definitional expansion of `rescaledEigenvector`. -/
theorem rescaledEigenvector_def (v : ι → ℝ) :
    rescaledEigenvector v = (vecMaxAbs v)⁻¹ • v := by
  rfl

@[simp, grind =]
theorem rescaledEigenvector_apply (v : ι → ℝ) (i : ι) :
    rescaledEigenvector v i = v i / vecMaxAbs v := by
  rw [rescaledEigenvector_def, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- Every coordinate of `rescaledEigenvector v` has absolute value at most `1`. -/
theorem abs_rescaledEigenvector_le_one (v : ι → ℝ) (i : ι) :
    |rescaledEigenvector v i| ≤ 1 := by
  rw [rescaledEigenvector_apply, abs_div, abs_of_nonneg (vecMaxAbs_nonneg v)]
  by_cases hv : vecMaxAbs v = 0
  · simp [hv]
  · have hpos : 0 < vecMaxAbs v := lt_of_le_of_ne (vecMaxAbs_nonneg v) (Ne.symm hv)
    exact (div_le_one hpos).mpr (abs_le_vecMaxAbs v i)

/-- Every nonzero vector `v` satisfies `vecMaxAbs (rescaledEigenvector v) = 1`
(``, L370: "rescale the eigenvectors so the maximum value equals
one"). -/
theorem vecMaxAbs_rescaledEigenvector_eq_one {v : ι → ℝ} (hv : v ≠ 0) :
    vecMaxAbs (rescaledEigenvector v) = 1 := by
  have hpos : 0 < vecMaxAbs v := (vecMaxAbs_pos_iff v).2 hv
  rw [rescaledEigenvector_def, vecMaxAbs_smul, abs_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- Attainment of unit magnitude `|rescaledEigenvector v i| = 1` at a maximizing coordinate. -/
theorem exists_abs_rescaledEigenvector_eq_one {v : ι → ℝ} (hv : v ≠ 0) :
    ∃ i, |rescaledEigenvector v i| = 1 := by
  rw [← vecMaxAbs_rescaledEigenvector_eq_one hv]
  exact exists_abs_eq_vecMaxAbs (rescaledEigenvector v)

/-- Sign invariance of `|rescaledEigenvector (-v) i|` under eigenvector sign flip `v ↦ -v`. -/
theorem abs_rescaledEigenvector_neg (v : ι → ℝ) (i : ι) :
    |rescaledEigenvector (-v) i| = |rescaledEigenvector v i| := by
  simp [rescaledEigenvector_apply, abs_div, abs_neg]

/-- Positive scalar invariance `rescaledEigenvector (c • v) = rescaledEigenvector v` (`c > 0`). -/
theorem rescaledEigenvector_pos_smul {c : ℝ} (hc : 0 < c) (v : ι → ℝ) :
    rescaledEigenvector (c • v) = rescaledEigenvector v := by
  ext i
  simp only [rescaledEigenvector_apply, Pi.smul_apply, smul_eq_mul, vecMaxAbs_smul,
    abs_of_pos hc]
  by_cases hv : vecMaxAbs v = 0
  · simp [hv]
  · field_simp [hc.ne', hv]

/-- Exact equivalence between rescaled and unrescaled loading thresholds. -/
theorem abs_rescaledEigenvector_le_iff {v : ι → ℝ} (hv : v ≠ 0) (i : ι) (tau : ℝ) :
    |rescaledEigenvector v i| ≤ tau ↔ |v i| ≤ tau * vecMaxAbs v := by
  have hpos : 0 < vecMaxAbs v := (vecMaxAbs_pos_iff v).2 hv
  rw [rescaledEigenvector_apply, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]

/-- Sharp `1 / √M ≤ vecMaxAbs v ≤ 1` bounds for any unit-`ℓ²` eigenvector `v ⬝ᵥ v = 1`. -/
theorem unit_vec_vecMaxAbs_bounds {v : ι → ℝ} (hv : v ⬝ᵥ v = 1) :
    1 / Real.sqrt (Fintype.card ι : ℝ) ≤ vecMaxAbs v ∧ vecMaxAbs v ≤ 1 := by
  have hM : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ∑ i, v i ^ 2 = 1 := by simpa [dotProduct, sq] using hv
  have hup : vecMaxAbs v ≤ 1 := by
    obtain ⟨i, hi⟩ := exists_abs_eq_vecMaxAbs v
    rw [← hi]
    refine (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp ?_
    rw [sq_abs, one_pow, ← hsq]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ i)
  have hlow : 1 / Real.sqrt (Fintype.card ι : ℝ) ≤ vecMaxAbs v := by
    have hsum_le : (1 : ℝ) ≤ (Fintype.card ι : ℝ) * vecMaxAbs v ^ 2 := by
      rw [← hsq]
      calc ∑ i, v i ^ 2
          ≤ ∑ _i : ι, vecMaxAbs v ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (vecMaxAbs_nonneg v)).2
              (abs_le_vecMaxAbs v i)
        _ = (Fintype.card ι : ℝ) * vecMaxAbs v ^ 2 := by simp
    have hdiv : 1 / (Fintype.card ι : ℝ) ≤ vecMaxAbs v ^ 2 :=
      (div_le_iff₀' hM).mpr hsum_le
    refine (sq_le_sq₀ (by positivity) (vecMaxAbs_nonneg v)).mp ?_
    rwa [div_pow, one_pow, Real.sq_sqrt hM.le]
  exact ⟨hlow, hup⟩

/-- Projective/sign invariance of `|rescaledEigenvector v i|`: multiplying `v` by any nonzero
scalar `a ≠ 0` (in particular flipping an eigenvector's sign `a = -1`) leaves
`|rescaledEigenvector (a • v) i|` unchanged. -/
theorem abs_rescaledEigenvector_smul {a : ℝ} (ha : a ≠ 0) (v : ι → ℝ) (i : ι) :
    |rescaledEigenvector (a • v) i| = |rescaledEigenvector v i| := by
  have hmax : vecMaxAbs (a • v) = |a| * vecMaxAbs v := by
    apply le_antisymm
    · rw [vecMaxAbs_le_iff]
      intro k
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le_vecMaxAbs v k) (abs_nonneg a)
    · obtain ⟨k, hk⟩ := exists_abs_eq_vecMaxAbs v
      calc |a| * vecMaxAbs v
          = |(a • v) k| := by rw [← hk, Pi.smul_apply, smul_eq_mul, abs_mul]
        _ ≤ vecMaxAbs (a • v) := abs_le_vecMaxAbs (a • v) k
  rw [rescaledEigenvector_apply, rescaledEigenvector_apply, hmax, Pi.smul_apply, smul_eq_mul,
    abs_div, abs_div, abs_mul, abs_of_nonneg (mul_nonneg (abs_nonneg a) (vecMaxAbs_nonneg v)),
    abs_of_nonneg (vecMaxAbs_nonneg v), mul_div_mul_left _ _ (abs_ne_zero.mpr ha)]

/-- Matrix of max-rescaled column eigenvectors (``). -/
noncomputable def rescaleCols (U : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ rescaledEigenvector (eigCol U j) i

/-- Definitional expansion of `rescaleCols`. -/
theorem rescaleCols_def (U : Matrix ι ι ℝ) :
    rescaleCols U = fun i j ↦ rescaledEigenvector (eigCol U j) i := by
  rfl

@[simp, grind =]
theorem rescaleCols_apply (U : Matrix ι ι ℝ) (i j : ι) :
    rescaleCols U i j = rescaledEigenvector (eigCol U j) i := by
  rfl

/-- **Algorithm 6.1 (``)**: correlation-based PLA checking the
max-rescaled eigenvectors `rescaleCols U` of $\mathbf{P} = \mathrm{covToCorr}(S)$ in Step 1
and covariance explained variance `plaExplainedVar lam V D Delta ≤ θ` in Step 2. -/
def PlaCorScaleAccepts [DecidableEq ι] (lam : ι → ℝ) (V U : Matrix ι ι ℝ)
    (D Delta : Finset ι) (tau theta : ℝ) : Prop :=
  IsDiscardIndexPair D Delta ∧ IsOffBlockSmall (rescaleCols U) D Delta tau ∧
    plaExplainedVar lam V D Delta ≤ theta

/-- Definitional expansion of `PlaCorScaleAccepts`. -/
theorem plaCorScaleAccepts_def [DecidableEq ι] (lam : ι → ℝ) (V U : Matrix ι ι ℝ)
    (D Delta : Finset ι) (tau theta : ℝ) :
    PlaCorScaleAccepts lam V U D Delta tau theta ↔
      IsDiscardIndexPair D Delta ∧ IsOffBlockSmall (rescaleCols U) D Delta tau ∧
        plaExplainedVar lam V D Delta ≤ theta := by
  rfl

@[simp, grind =]
theorem plaCorScaleAccepts_iff [DecidableEq ι] {lam : ι → ℝ} {V U : Matrix ι ι ℝ}
    {D Delta : Finset ι} {tau theta : ℝ} :
    PlaCorScaleAccepts lam V U D Delta tau theta ↔
      IsDiscardIndexPair D Delta ∧ IsOffBlockSmall (rescaleCols U) D Delta tau ∧
        plaExplainedVar lam V D Delta ≤ theta := by
  rfl

/-- Rescaled threshold comparison: Step 1 of Algorithm 6.1 holds if and only if each off-block
entry $|U_{d, \delta}|$ is bounded by $\tau \max_i |U_{i, \delta}|$. -/
theorem isOffBlockSmall_rescaleCols_iff {U : Matrix ι ι ℝ}
    (hcol : ∀ δ, eigCol U δ ≠ 0) {D Delta : Finset ι} {tau : ℝ} :
    IsOffBlockSmall (rescaleCols U) D Delta tau ↔
      ∀ δ ∈ Delta, ∀ d ∉ D, |U d δ| ≤ tau * vecMaxAbs (eigCol U δ) := by
  simp only [isOffBlockSmall_iff, rescaleCols_apply]
  refine forall₂_congr fun δ _ ↦ forall₂_congr fun d _ ↦ ?_
  simpa [eigCol_apply] using abs_rescaledEigenvector_le_iff (hcol δ) d tau

/-- Scale and sign invariance of Step 1 of Algorithm 6.1 (``): positive
diagonal rescaling `D_c = diag(c)` (`c_i > 0`) preserves `covToCorr S`, and any eigenmatrix `U'`
whose `Delta`-columns are nonzero scalar multiples (e.g., `±1` sign flips) of `U`'s `Delta`-columns
satisfies the identical `IsOffBlockSmall (rescaleCols ·) D Delta τ` criterion. -/
theorem plaCorScale_stepOne_scale_invariant [DecidableEq ι] [Preorder ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {om : ι → ℝ} {U U' : Matrix ι ι ℝ}
    (heig : IsSortedEigenDecomp (Matrix.covToCorr S) om U)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    {D Delta : Finset ι} {s : ι → ℝ}
    (hcol : ∀ δ ∈ Delta, s δ ≠ 0 ∧ eigCol U' δ = s δ • eigCol U δ) (tau : ℝ) :
    (Matrix.diagonal c * S * Matrix.diagonal c).PosDef ∧
      IsSortedEigenDecomp (Matrix.covToCorr (Matrix.diagonal c * S * Matrix.diagonal c)) om U ∧
      (IsOffBlockSmall (rescaleCols U') D Delta tau ↔
        IsOffBlockSmall (rescaleCols U) D Delta tau) := by
  obtain ⟨hpd, heig'⟩ := plaCor_stepOne_scale_invariant hS heig hc
  refine ⟨hpd, heig', ?_⟩
  simp only [isOffBlockSmall_iff, rescaleCols_apply]
  refine forall₂_congr fun δ hδ ↦ forall₂_congr fun d _ ↦ ?_
  obtain ⟨hs, hEq⟩ := hcol δ hδ
  rw [hEq, abs_rescaledEigenvector_smul hs]

end RescaledEigenvectors

/-! ### 3. Concrete Non-Degenerate `Fin 3` Correlation-PLA Witness -/

section Witness

/-- Concrete `3 × 3` positive-definite two-block covariance witness
$S = \begin{pmatrix} 1/2 & 0 & 0 \\ 0 & 5 & 3 \\ 0 & 3 & 5 \end{pmatrix}$ (block `{0}` of
variance `1/2` uncorrelated with correlated `2 × 2` block `{1, 2}` of trace `10`):
1. `S` is strictly positive definite (`S.PosDef`), realized as a `Matrix.sampleCovariance`;
2. Correlation PCA explained variance of `{0}` collapses to `1 / 3`
   (`pcaExplainedVar omSorted {1} = 1 / 3`), whereas true covariance explained variance is
   `(1/2) / (21/2) = 1 / 21 ≤ 0.05`;
3. `PlaCovAccepts`, `PlaCorAccepts`, and `PlaCorScaleAccepts` all accept discarding `D = {0}`. -/
theorem correlationPla_finThree_witness :
    let S : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![(1 : ℝ) / 2, 0, 0], ![0, 5, 3], ![0, 3, 5]]
    let lam : Fin 3 → ℝ := ![8, 2, (1 : ℝ) / 2]
    let V : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, 0, 1], ![1 / √2, 1 / √2, 0], ![1 / √2, -(1 / √2), 0]]
    let omSorted : Fin 3 → ℝ := ![8 / 5, 1, 2 / 5]
    let U : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, 1, 0], ![1 / √2, 0, 1 / √2], ![1 / √2, 0, -(1 / √2)]]
    S.PosDef ∧
    (∃ X : Matrix (Fin 3) (Fin 3) ℝ, Matrix.sampleCovariance X = S) ∧
    IsSortedEigenDecomp S lam V ∧
    IsSortedEigenDecomp (Matrix.covToCorr S) omSorted U ∧
    pcaExplainedVar omSorted ({1} : Finset (Fin 3)) = 1 / 3 ∧
    plaExplainedVar lam V ({0} : Finset (Fin 3)) ({2} : Finset (Fin 3)) = 1 / 21 ∧
    PlaCovAccepts lam V ({0} : Finset (Fin 3)) ({2} : Finset (Fin 3)) 0 (1 / 20) ∧
    PlaCorAccepts lam V U ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3)) 0 (1 / 20) ∧
    PlaCorScaleAccepts lam V U ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3)) 0 (1 / 20) := by
  intro S lam V omSorted U
  have hsq2 : (√2 : ℝ)⁻¹ * (√2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hV_orth : V ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [V, Fin.sum_univ_three, hsq2] <;> ring
  have hU_orth : U ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [U, Fin.sum_univ_three, hsq2] <;> ring
  have hanti_lam : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [lam] <;> norm_num
  have hanti_om : Antitone omSorted := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [omSorted] <;> norm_num
  have hS_decomp : S = V * diagonal lam * Vᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero]
    fin_cases i <;> fin_cases j <;>
      simp [S, V, lam, Fin.sum_univ_three] <;> ring_nf <;>
      simp [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> norm_num
  have heigS : IsSortedEigenDecomp S lam V :=
    (isSortedEigenDecomp_iff).2 ⟨hV_orth, hanti_lam, hS_decomp⟩
  have hS_symm : S.IsHermitian := isHermitian_of_isSortedEigenDecomp heigS
  have hS_pd : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hS_symm, fun x hx ↦ ?_⟩
    have hsos : star x ⬝ᵥ (S *ᵥ x) =
        (1 / 2 : ℝ) * x 0 ^ 2 + 4 * (x 1 + x 2) ^ 2 + (x 1 - x 2) ^ 2 := by
      simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hsos]
    by_contra hle
    push Not at hle
    have h1 := sq_nonneg (x 0)
    have h2 := sq_nonneg (x 1 + x 2)
    have h3 := sq_nonneg (x 1 - x 2)
    have hx0 : x 0 = 0 := by nlinarith
    have hsum0 : x 1 + x 2 = 0 := by nlinarith
    have hdiff0 : x 1 - x 2 = 0 := by nlinarith
    have hx1 : x 1 = 0 := by linarith
    have hx2 : x 2 = 0 := by linarith
    apply hx
    ext k; fin_cases k <;> assumption
  have hcorr_eq : Matrix.covToCorr S =
      Matrix.of ![![1, 0, 0], ![0, 1, (3 : ℝ) / 5], ![0, (3 : ℝ) / 5, 1]] := by
    have h2 : √2 * (2 : ℝ)⁻¹ * √2 = 1 := by
      rw [mul_right_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have h55 : (√5 : ℝ)⁻¹ * 5 * (√5)⁻¹ = 1 := by
      rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    have h53 : (√5 : ℝ)⁻¹ * 3 * (√5)⁻¹ = 3 / 5 := by
      rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.covToCorr_apply, h2, h55, h53]
  have hP_decomp : Matrix.covToCorr S = U * diagonal omSorted * Uᵀ := by
    rw [hcorr_eq]
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero]
    fin_cases i <;> fin_cases j <;>
      simp [U, omSorted, Fin.sum_univ_three] <;> ring_nf <;>
      simp [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> norm_num
  have heigP : IsSortedEigenDecomp (Matrix.covToCorr S) omSorted U :=
    (isSortedEigenDecomp_iff).2 ⟨hU_orth, hanti_om, hP_decomp⟩
  have hoffU0 : ∀ δ ∈ ({1} : Finset (Fin 3)), ∀ b ∉ ({0} : Finset (Fin 3)), U b δ = 0 := by
    intro δ hδ b hb
    have hδ1 : δ = 1 := Finset.mem_singleton.1 hδ
    subst hδ1
    fin_cases b
    · exact False.elim (hb (Finset.mem_singleton_self 0))
    · simp [U]
    · simp [U]
  have hpcaP : pcaExplainedVar omSorted ({1} : Finset (Fin 3)) = 1 / 3 := by
    simpa using
      pcaExplainedVar_covToCorr_eq_card_div hS_pd heigP (B := {0}) (Delta := {1}) rfl hoffU0
  have hplaS : plaExplainedVar lam V ({0} : Finset (Fin 3)) ({2} : Finset (Fin 3)) = 1 / 21 := by
    rw [plaExplainedVar_eq_blockTrace_div_trace heigS]
    simp [S, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    norm_num
  have hplaS1 : plaExplainedVar lam V ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3)) = 1 / 21 := by
    rw [plaExplainedVar_eq_blockTrace_div_trace heigS]
    simp [S, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    norm_num
  have hnu0 : ({0} : Finset (Fin 3)) ≠ Finset.univ := by
    intro huniv
    have h1 : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) := by rw [huniv]; exact Finset.mem_univ 1
    simp at h1
  have hpair2 : IsDiscardIndexPair ({0} : Finset (Fin 3)) ({2} : Finset (Fin 3)) :=
    (isDiscardIndexPair_iff).2 ⟨Finset.singleton_nonempty 0, hnu0, rfl⟩
  have hpair1 : IsDiscardIndexPair ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3)) :=
    (isDiscardIndexPair_iff).2 ⟨Finset.singleton_nonempty 0, hnu0, rfl⟩
  have hoffV : IsOffBlockSmall V ({0} : Finset (Fin 3)) ({2} : Finset (Fin 3)) 0 := by
    rw [isOffBlockSmall_iff]
    intro δ hδ d hd
    have hδ2 : δ = 2 := Finset.mem_singleton.1 hδ
    subst hδ2
    fin_cases d
    · exact False.elim (hd (Finset.mem_singleton_self 0))
    · simp [V]
    · simp [V]
  have hoffU : IsOffBlockSmall U ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3)) 0 := by
    rw [isOffBlockSmall_iff]
    intro δ hδ d hd
    rw [hoffU0 δ hδ d hd, abs_zero]
  have hoffUscale :
      IsOffBlockSmall (rescaleCols U) ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3)) 0 := by
    rw [isOffBlockSmall_iff]
    intro δ hδ d hd
    have hδ1 : δ = 1 := Finset.mem_singleton.1 hδ
    subst hδ1
    rw [rescaleCols_apply, rescaledEigenvector_apply, eigCol_apply, hoffU0 1 hδ d hd, zero_div,
      abs_zero]
  refine ⟨hS_pd, posDef_eq_sampleCovariance (by norm_num) hS_pd, heigS, heigP, hpcaP, hplaS,
    ?_, ?_, ?_⟩
  · exact (plaCovAccepts_iff).2 ⟨hpair2, hoffV, by linarith⟩
  · exact (plaCorAccepts_iff).2 ⟨hpair1, hoffU, by linarith⟩
  · exact (plaCorScaleAccepts_iff).2 ⟨hpair1, hoffUscale, by linarith⟩

end Witness

end Papers.arxiv_2102_09912

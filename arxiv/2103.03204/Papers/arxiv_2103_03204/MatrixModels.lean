module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alicja Dembczak-Kołodziejczyk and Anna Lytova,
"On the empirical spectral distribution for certain models related to sample covariance matrices
with different correlations", arXiv:2103.03204 (v1), https://arxiv.org/abs/2103.03204. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.RandomMatrix.RandomRoundingNet
public import PaperLib.Probability.SpikedSampleCovariance.ResolventAlgebra

/-!
# Deterministic Matrix Models and Resolvent Perturbations for `arXiv:2103.03204v1`

This module develops the deterministic real-to-complex vector and bilinear-form helpers,
weighted rank-one Sherman–Morrison resolvent identities, and symmetric rank-two Woodbury resolvent
identities for `arXiv:2103.03204v1`.

## Main declarations

* `Papers.«arxiv-2103.03204».vecOfReal`, `Papers.«arxiv-2103.03204».norm_toLp_two_sq`,
  `Papers.«arxiv-2103.03204».trace_vecMulVec_self`,
  `Papers.«arxiv-2103.03204».norm_dotProduct_mulVec_vecOfReal_le`,
  `Papers.«arxiv-2103.03204».dotProduct_mulVec_vecOfReal_symm`,
  `Papers.«arxiv-2103.03204».IsHermitian.transpose_inv_map_ofReal_sub_smul_one`,
  `Papers.«arxiv-2103.03204».opNorm_map_ofReal_le`,
  `Papers.«arxiv-2103.03204».frobeniusNorm_le_sqrt_card_mul_opNorm`.
* `Papers.«arxiv-2103.03204».weightedRankOneSum`,
  `Papers.«arxiv-2103.03204».weightedRankOneSumErase`,
  `Papers.«arxiv-2103.03204».IsHermitian.one_add_mul_dotProduct_resolvent_ne_zero`,
  `Papers.«arxiv-2103.03204».IsHermitian.inv_one_add_mul_dotProduct_resolvent`,
  `Papers.«arxiv-2103.03204».IsHermitian.norm_inv_one_add_mul_dotProduct_resolvent_le`,
  `Papers.«arxiv-2103.03204».IsHermitian.dotProduct_mul_inv_map_ofReal_add_smul_vecMulVec`,
  `Papers.«arxiv-2103.03204».IsHermitian.norm_dotProduct_mul_resolvent_div_one_add_le`,
  `Papers.«arxiv-2103.03204».IsHermitian.norm_trace_mul_inv_map_ofReal_add_smul_vecMulVec_sub_le`.
* `Papers.«arxiv-2103.03204».symmetricRankTwoSum`,
  `Papers.«arxiv-2103.03204».symmetricRankTwoSumErase`,
  `Papers.«arxiv-2103.03204».rankTwoDenom`,
  `Papers.«arxiv-2103.03204».IsHermitian.re_rankTwoDenom_ge_half`,
  `Papers.«arxiv-2103.03204».IsHermitian.norm_rankTwoDenom_ge_half`,
  `Papers.«arxiv-2103.03204».IsHermitian.inv_map_ofReal_add_smul_symmVecMulVec_mulVec`,
  `Papers.«arxiv-2103.03204».IsHermitian.mul_dotProduct_mul_inv_map_ofReal_add_smul_symmVecMulVec`,
  and `IsHermitian.norm_trace_mul_inv_map_ofReal_add_smul_symmVecMulVec_sub_le`.

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`):
  `\eqref{AL1}`, `\eqref{rankone}`, `\eqref{ranktwo}`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_03204

open Matrix Real Set
open scoped BigOperators Matrix MatrixOrder NNReal Matrix.Norms.L2Operator

section RealComplexVectors

variable {ι : Type*}

/-- Embed a real coordinate vector `u : ι → ℝ` into `ι → ℂ`. -/
def vecOfReal (u : ι → ℝ) : ι → ℂ := fun i ↦ (u i : ℂ)

theorem vecOfReal_def (u : ι → ℝ) : vecOfReal u = fun i ↦ (u i : ℂ) := by rfl

@[simp, grind =]
theorem vecOfReal_apply (u : ι → ℝ) (i : ι) : vecOfReal u i = (u i : ℂ) := by rfl

@[simp, grind =]
theorem star_vecOfReal (u : ι → ℝ) : star (vecOfReal u) = vecOfReal u := by ext i; simp

@[simp, grind =]
theorem vecOfReal_zero : vecOfReal (0 : ι → ℝ) = 0 := by ext i; simp

/-- Complexifying a real outer product `vecMulVec u v` produces the complex outer product. -/
theorem map_ofReal_vecMulVec (u v : ι → ℝ) :
    (vecMulVec u v).map Complex.ofReal = vecMulVec (vecOfReal u) (vecOfReal v) := by
  ext i j; simp [vecMulVec_apply]

/-- For a symmetric complex matrix `G`, `vecOfReal u ⬝ᵥ (G *ᵥ vecOfReal v)` is symmetric. -/
theorem dotProduct_mulVec_vecOfReal_symm [Fintype ι] {G : Matrix ι ι ℂ} (hG : Gᵀ = G)
    (u v : ι → ℝ) :
    vecOfReal u ⬝ᵥ (G *ᵥ vecOfReal v) = vecOfReal v ⬝ᵥ (G *ᵥ vecOfReal u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hG, dotProduct_comm]

@[simp, grind =]
theorem norm_toLp_two_sq [Fintype ι] (u : ι → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = ∑ i, u i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- The trace of `vecMulVec u u` equals the squared Euclidean norm `‖WithLp.toLp 2 u‖ ^ 2`. -/
@[grind =] theorem trace_vecMulVec_self [Fintype ι] (u : ι → ℝ) :
    (vecMulVec u u).trace = ‖WithLp.toLp 2 u‖ ^ 2 := by
  rw [trace_vecMulVec, norm_toLp_two_sq, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm

@[simp, grind =]
theorem norm_toLp_vecOfReal [Fintype ι] (u : ι → ℝ) :
    ‖WithLp.toLp 2 (vecOfReal u)‖ = ‖WithLp.toLp 2 u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, norm_toLp_two_sq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma norm_dotProduct_le [Fintype ι] (x y : ι → ℂ) :
    ‖x ⬝ᵥ y‖ ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  let xL : EuclideanSpace ℂ ι := WithLp.toLp 2 (star x)
  let yL : EuclideanSpace ℂ ι := WithLp.toLp 2 y
  have hinner : inner ℂ xL yL = x ⬝ᵥ y := by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [xL, yL, mul_comm]
  have hxL : ‖xL‖ = ‖WithLp.toLp 2 x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [xL]
  rw [← hinner, ← hxL]
  exact norm_inner_le_norm xL yL

/-- Cauchy–Schwarz and operator-norm bound for a complex matrix bilinear form on real vectors. -/
theorem norm_dotProduct_mulVec_vecOfReal_le [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (u v : ι → ℝ) :
    ‖vecOfReal u ⬝ᵥ (G *ᵥ vecOfReal v)‖ ≤
      ‖G‖ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have h1 := norm_dotProduct_le (vecOfReal u) (G *ᵥ vecOfReal v)
  have h2 := G.l2_opNorm_mulVec (WithLp.toLp 2 (vecOfReal v))
  rw [norm_toLp_vecOfReal] at h1 h2
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))).trans_eq (by ring)

/-- The resolvent `(S.map Complex.ofReal - z • 1)⁻¹` of a real Hermitian matrix `S` is complex
symmetric (`Gᵀ = G`). -/
theorem IsHermitian.transpose_inv_map_ofReal_sub_smul_one [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (z : ℂ) :
    ((S.map Complex.ofReal - z • 1)⁻¹)ᵀ = (S.map Complex.ofReal - z • 1)⁻¹ := by
  rw [transpose_nonsing_inv]
  congr 1
  have hST : (S.map Complex.ofReal)ᵀ = S.map Complex.ofReal := by
    ext i j
    have hij : S j i = S i j := by simpa [conjTranspose_apply] using congrFun (congrFun hS.eq i) j
    simp [hij]
  rw [transpose_sub, hST, transpose_smul, transpose_one]

/-- The Frobenius norm of a square real matrix is bounded by `√(card ι)` times its Euclidean
operator norm. -/
theorem frobeniusNorm_le_sqrt_card_mul_opNorm [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    A.matrixFrobNorm ≤ Real.sqrt (Fintype.card ι) * ‖A‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Matrix.matrixFrobNorm_sq_real, Finset.sum_comm, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hcol (j : ι) : ∑ i, A i j ^ 2 ≤ ‖A‖ ^ 2 := by
    let ej : EuclideanSpace ℝ ι := PiLp.single 2 j 1
    have hej : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
    have hmul : ∑ i, A i j ^ 2 = ‖WithLp.toLp 2 (A *ᵥ ej.ofLp)‖ ^ 2 := by
      rw [norm_toLp_two_sq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [ej, mulVec_single]
    rw [hmul]
    have hb := A.l2_opNorm_mulVec ej; rw [hej, mul_one] at hb
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hb
  exact (Finset.sum_le_sum fun j _ ↦ hcol j).trans_eq (by simp)

/-- Complexifying entries does not increase the Euclidean operator norm of a real matrix. -/
theorem opNorm_map_ofReal_le [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) :
    ‖Q.map Complex.ofReal‖ ≤ ‖Q‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q) fun v ↦ ?_
  let vre : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ (v.ofLp i).re
  let vim : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ (v.ofLp i).im
  have hv_sq : ‖vre‖ ^ 2 + ‖vim‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [vre, vim, Real.norm_eq_abs, sq_abs]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hmul_sq : ‖(Q.map Complex.ofReal).toEuclideanLin v‖ ^ 2 =
      ‖Q.toEuclideanLin vre‖ ^ 2 + ‖Q.toEuclideanLin vim‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hre : (((Q.map Complex.ofReal).toEuclideanLin v).ofLp i).re =
        (Q.toEuclideanLin vre).ofLp i := by
      simp [vre, Matrix.mulVec, dotProduct, Complex.re_sum]
    have him : (((Q.map Complex.ofReal).toEuclideanLin v).ofLp i).im =
        (Q.toEuclideanLin vim).ofLp i := by
      simp [vim, Matrix.mulVec, dotProduct, Complex.im_sum]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    simp [Real.norm_eq_abs, sq]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have h1 : ‖Q.toEuclideanLin vre‖ ^ 2 ≤ (‖Q‖ * ‖vre‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Q.l2_opNorm_mulVec vre) 2
  have h2 : ‖Q.toEuclideanLin vim‖ ^ 2 ≤ (‖Q‖ * ‖vim‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Q.l2_opNorm_mulVec vim) 2
  calc
    ‖(Q.map Complex.ofReal).toEuclideanLin v‖ ^ 2
        = ‖Q.toEuclideanLin vre‖ ^ 2 + ‖Q.toEuclideanLin vim‖ ^ 2 := hmul_sq
    _ ≤ (‖Q‖ * ‖vre‖) ^ 2 + (‖Q‖ * ‖vim‖) ^ 2 := add_le_add h1 h2
    _ = ‖Q‖ ^ 2 * (‖vre‖ ^ 2 + ‖vim‖ ^ 2) := by ring
    _ = (‖Q‖ * ‖v‖) ^ 2 := by rw [hv_sq]; ring

end RealComplexVectors

/-! ### 2. Weighted rank-one sum and Sherman–Morrison resolvent lemmas -/

section RankOnePerturbation

/-- Weighted sum of rank-one outer products `∑ a, ξ a • vecMulVec (y a) (y a)`. -/
def weightedRankOneSum {α ι : Type*} [Fintype α] (ξ : α → ℝ) (y : α → ι → ℝ) : Matrix ι ι ℝ :=
  ∑ a, ξ a • vecMulVec (y a) (y a)

theorem weightedRankOneSum_def {α ι : Type*} [Fintype α] (ξ : α → ℝ) (y : α → ι → ℝ) :
    weightedRankOneSum ξ y = ∑ a, ξ a • vecMulVec (y a) (y a) := by rfl

@[simp, grind =]
theorem weightedRankOneSum_apply {α ι : Type*} [Fintype α] (ξ : α → ℝ) (y : α → ι → ℝ)
    (i j : ι) : weightedRankOneSum ξ y i j = ∑ a, ξ a * (y a i * y a j) := by
  simp [weightedRankOneSum_def, Matrix.sum_apply, vecMulVec_apply]

/-- Leave-one-out weighted rank-one sum omitting index `a`. -/
def weightedRankOneSumErase {α ι : Type*} [Fintype α] [DecidableEq α]
    (ξ : α → ℝ) (y : α → ι → ℝ) (a : α) : Matrix ι ι ℝ :=
  ∑ b ∈ Finset.univ.erase a, ξ b • vecMulVec (y b) (y b)

theorem weightedRankOneSumErase_def {α ι : Type*} [Fintype α] [DecidableEq α]
    (ξ : α → ℝ) (y : α → ι → ℝ) (a : α) :
    weightedRankOneSumErase ξ y a = ∑ b ∈ Finset.univ.erase a, ξ b • vecMulVec (y b) (y b) := by rfl

@[simp, grind =]
theorem weightedRankOneSumErase_apply {α ι : Type*} [Fintype α] [DecidableEq α]
    (ξ : α → ℝ) (y : α → ι → ℝ) (a : α) (i j : ι) :
    weightedRankOneSumErase ξ y a i j = ∑ b ∈ Finset.univ.erase a, ξ b * (y b i * y b j) := by
  simp [weightedRankOneSumErase_def, Matrix.sum_apply, vecMulVec_apply]

private lemma isHermitian_smul_vecMulVec_self {ι : Type*} (c : ℝ) (u : ι → ℝ) :
    (c • vecMulVec u u).IsHermitian := by
  ext i j; simp [conjTranspose_apply, vecMulVec_apply, mul_comm (u j) (u i)]

/-- `weightedRankOneSum ξ y` is Hermitian (symmetric) for arbitrary real weights `ξ`. -/
theorem isHermitian_weightedRankOneSum {α ι : Type*} [Fintype α] (ξ : α → ℝ) (y : α → ι → ℝ) :
    (weightedRankOneSum ξ y).IsHermitian := by
  ext i j; simp [weightedRankOneSum_apply, mul_comm (y _ j) (y _ i)]

/-- `weightedRankOneSumErase ξ y a` is Hermitian (symmetric) for arbitrary real weights `ξ`. -/
theorem isHermitian_weightedRankOneSumErase {α ι : Type*} [Fintype α] [DecidableEq α]
    (ξ : α → ℝ) (y : α → ι → ℝ) (a : α) :
    (weightedRankOneSumErase ξ y a).IsHermitian := by
  ext i j; simp [weightedRankOneSumErase_apply, mul_comm (y _ j) (y _ i)]

/-- Decomposition of `weightedRankOneSum` into `weightedRankOneSumErase` plus the `a`-th term. -/
theorem weightedRankOneSum_eq_erase_add {α ι : Type*} [Fintype α] [DecidableEq α]
    (ξ : α → ℝ) (y : α → ι → ℝ) (a : α) :
    weightedRankOneSum ξ y = weightedRankOneSumErase ξ y a + ξ a • vecMulVec (y a) (y a) := by
  rw [weightedRankOneSum_def, weightedRankOneSumErase_def, add_comm]
  exact (Finset.add_sum_erase Finset.univ
    (fun b ↦ ξ b • vecMulVec (y b) (y b)) (Finset.mem_univ a)).symm

private lemma map_ofReal_add_smul_vecMulVec {ι : Type*} (S : Matrix ι ι ℝ) (c : ℝ) (u : ι → ℝ) :
    (S + c • vecMulVec u u).map Complex.ofReal =
      S.map Complex.ofReal + (c : ℂ) • vecMulVec (vecOfReal u) (vecOfReal u) := by
  ext i j; simp [vecMulVec_apply]

private lemma trace_mul_vecMulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (x y : ι → ℂ) :
    (M * vecMulVec x y).trace = y ⬝ᵥ (M *ᵥ x) := by
  simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

section ShermanMorrison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonvanishing of `1 + c (u, G₀ u)` for real Hermitian `S`, real `c`, and `z.im ≠ 0`. -/
theorem IsHermitian.one_add_mul_dotProduct_resolvent_ne_zero {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (c : ℝ) (u : ι → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    1 + (c : ℂ) * (vecOfReal u ⬝ᵥ ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal u)) ≠ 0 := by
  have h := hS.map_ofReal.one_add_mul_dotProduct_inv_sub_smul_one_ne_zero c (vecOfReal u) hz
  rwa [star_vecOfReal, RCLike.ofReal_eq_complex_ofReal] at h

/-- Rank-one Woodbury column identity for a real rank-one perturbation of a real Hermitian
matrix. -/
theorem IsHermitian.inv_map_ofReal_add_smul_vecMulVec_sub_smul_one_mulVec {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (c : ℝ) (u : ι → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ((S + c • vecMulVec u u).map Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal u =
      (1 + (c : ℂ) * (vecOfReal u ⬝ᵥ ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal u)))⁻¹ •
        ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal u) := by
  rw [map_ofReal_add_smul_vecMulVec]
  have h := hS.map_ofReal.inv_add_smul_vecMulVec_sub_smul_one_mulVec c (vecOfReal u) hz
  rwa [star_vecOfReal] at h

/-- Inverse Sherman–Morrison denominator identity `(1 + c (u, G₀ u))⁻¹ = 1 - c (u, G u)`. -/
theorem IsHermitian.inv_one_add_mul_dotProduct_resolvent {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (c : ℝ) (u : ι → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (1 + (c : ℂ) * (vecOfReal u ⬝ᵥ ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal u)))⁻¹ =
      1 - (c : ℂ) * (vecOfReal u ⬝ᵥ
        (((S + c • vecMulVec u u).map Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal u)) := by
  have hden := IsHermitian.one_add_mul_dotProduct_resolvent_ne_zero hS c u hz
  rw [IsHermitian.inv_map_ofReal_add_smul_vecMulVec_sub_smul_one_mulVec hS c u hz, dotProduct_smul,
    smul_eq_mul]
  field_simp [hden]; ring

/-- Deterministic norm bound `‖(1 + c (u, G₀ u))⁻¹‖ ≤ 1 + |c| * ‖u‖₂² / |z.im|`. -/
theorem IsHermitian.norm_inv_one_add_mul_dotProduct_resolvent_le {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (c : ℝ) (u : ι → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(1 + (c : ℂ) * (vecOfReal u ⬝ᵥ ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal u)))⁻¹‖ ≤
      1 + |c| * ‖WithLp.toLp 2 u‖ ^ 2 / |z.im| := by
  rw [IsHermitian.inv_one_add_mul_dotProduct_resolvent hS c u hz]
  set G := ((S + c • vecMulVec u u).map Complex.ofReal - z • 1)⁻¹
  have hS' := hS.add (isHermitian_smul_vecMulVec_self c u)
  have hG : ‖G‖ ≤ |z.im|⁻¹ := hS'.map_ofReal.l2_opNorm_inv_sub_smul_one_le hz
  have hquad : ‖vecOfReal u ⬝ᵥ (G *ᵥ vecOfReal u)‖ ≤ |z.im|⁻¹ * ‖WithLp.toLp 2 u‖ ^ 2 :=
    (norm_dotProduct_mulVec_vecOfReal_le G u u).trans
      ((by ring : ‖G‖ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 u‖ =
        ‖G‖ * ‖WithLp.toLp 2 u‖ ^ 2).le.trans (mul_le_mul_of_nonneg_right hG (sq_nonneg _)))
  calc
    ‖1 - (c : ℂ) * (vecOfReal u ⬝ᵥ (G *ᵥ vecOfReal u))‖
        ≤ ‖(1 : ℂ)‖ + ‖(c : ℂ) * (vecOfReal u ⬝ᵥ (G *ᵥ vecOfReal u))‖ := norm_sub_le _ _
    _ = 1 + |c| * ‖vecOfReal u ⬝ᵥ (G *ᵥ vecOfReal u)‖ := by simp
    _ ≤ 1 + |c| * (|z.im|⁻¹ * ‖WithLp.toLp 2 u‖ ^ 2) := by gcongr
    _ = 1 + |c| * ‖WithLp.toLp 2 u‖ ^ 2 / |z.im| := by ring

/-- Weighted rank-one quadratic form identity `(u, K G u) = (u, K G₀ u) / (1 + c (u, G₀ u))`. -/
theorem IsHermitian.dotProduct_mul_inv_map_ofReal_add_smul_vecMulVec {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (K : Matrix ι ι ℂ) (c : ℝ) (u : ι → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    vecOfReal u ⬝ᵥ ((K * ((S + c • vecMulVec u u).map Complex.ofReal - z • 1)⁻¹) *ᵥ vecOfReal u) =
      (vecOfReal u ⬝ᵥ ((K * (S.map Complex.ofReal - z • 1)⁻¹) *ᵥ vecOfReal u)) /
        (1 + (c : ℂ) * (vecOfReal u ⬝ᵥ ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal u))) := by
  rw [← mulVec_mulVec, IsHermitian.inv_map_ofReal_add_smul_vecMulVec_sub_smul_one_mulVec hS c u hz,
    mulVec_smul, mulVec_mulVec, dotProduct_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Uniform bound on `(u, K G₀ u) / (1 + c (u, G₀ u))` independent of `c`. -/
theorem IsHermitian.norm_dotProduct_mul_resolvent_div_one_add_le {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (K : Matrix ι ι ℂ) (c : ℝ) (u : ι → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(vecOfReal u ⬝ᵥ ((K * (S.map Complex.ofReal - z • 1)⁻¹) *ᵥ vecOfReal u)) /
        (1 + (c : ℂ) * (vecOfReal u ⬝ᵥ ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal u)))‖ ≤
      ‖K‖ * ‖WithLp.toLp 2 u‖ ^ 2 / |z.im| := by
  rw [← IsHermitian.dotProduct_mul_inv_map_ofReal_add_smul_vecMulVec hS K c u hz]
  set G := ((S + c • vecMulVec u u).map Complex.ofReal - z • 1)⁻¹
  have hS' := hS.add (isHermitian_smul_vecMulVec_self c u)
  have hKG : ‖K * G‖ ≤ ‖K‖ * |z.im|⁻¹ :=
    (norm_mul_le K G).trans
      (mul_le_mul_of_nonneg_left (hS'.map_ofReal.l2_opNorm_inv_sub_smul_one_le hz) (norm_nonneg K))
  calc
    ‖vecOfReal u ⬝ᵥ ((K * G) *ᵥ vecOfReal u)‖
        ≤ ‖K * G‖ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 u‖ :=
      norm_dotProduct_mulVec_vecOfReal_le (K * G) u u
    _ = ‖K * G‖ * ‖WithLp.toLp 2 u‖ ^ 2 := by ring
    _ ≤ (‖K‖ * |z.im|⁻¹) * ‖WithLp.toLp 2 u‖ ^ 2 := mul_le_mul_of_nonneg_right hKG (sq_nonneg _)
    _ = ‖K‖ * ‖WithLp.toLp 2 u‖ ^ 2 / |z.im| := by ring

/-- Exact trace difference identity `tr(K (G - G₀)) = -c (u, G₀ K G u)` for a rank-one update. -/
theorem IsHermitian.trace_mul_inv_map_ofReal_add_smul_vecMulVec_sub {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (K : Matrix ι ι ℂ) (c : ℝ) (u : ι → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (K * (((S + c • vecMulVec u u).map Complex.ofReal - z • 1)⁻¹ -
        (S.map Complex.ofReal - z • 1)⁻¹)).trace =
      -(c : ℂ) * (vecOfReal u ⬝ᵥ (((S.map Complex.ofReal - z • 1)⁻¹ * K *
        ((S + c • vecMulVec u u).map Complex.ofReal - z • 1)⁻¹) *ᵥ vecOfReal u)) := by
  have hS' := hS.add (isHermitian_smul_vecMulVec_self c u)
  have hres := hS'.map_ofReal.inv_sub_smul_one_sub_inv_sub_smul_one hS.map_ofReal hz hz
  have hdiff : S.map Complex.ofReal - (S + c • vecMulVec u u).map Complex.ofReal =
      -(c : ℂ) • vecMulVec (vecOfReal u) (vecOfReal u) := by ext i j; simp [vecMulVec_apply]
  rw [sub_self, zero_smul, add_zero, hdiff] at hres
  set G := ((S + c • vecMulVec u u).map Complex.ofReal - z • 1)⁻¹
  set G₀ := (S.map Complex.ofReal - z • 1)⁻¹
  rw [hres]
  have hmat : K * (G * (-(c : ℂ) • vecMulVec (vecOfReal u) (vecOfReal u)) * G₀) =
      -(c : ℂ) • ((K * G) * (vecMulVec (vecOfReal u) (vecOfReal u) * G₀)) := by
    simp [Matrix.mul_assoc]
  rw [hmat, trace_smul, smul_eq_mul, trace_mul_comm (K * G), Matrix.mul_assoc,
    trace_mul_comm (vecMulVec (vecOfReal u) (vecOfReal u)), ← Matrix.mul_assoc G₀ K G,
    trace_mul_vecMulVec]

/-- Weighted trace perturbation bound `‖tr(K (G - G₀))‖ ≤ |c| * ‖K‖ * ‖u‖₂² / (Im z)²`. -/
theorem IsHermitian.norm_trace_mul_inv_map_ofReal_add_smul_vecMulVec_sub_le {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (K : Matrix ι ι ℂ) (c : ℝ) (u : ι → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(K * (((S + c • vecMulVec u u).map Complex.ofReal - z • 1)⁻¹ -
        (S.map Complex.ofReal - z • 1)⁻¹)).trace‖ ≤
      |c| * ‖K‖ * ‖WithLp.toLp 2 u‖ ^ 2 / z.im ^ 2 := by
  rw [IsHermitian.trace_mul_inv_map_ofReal_add_smul_vecMulVec_sub hS K c u hz, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_eq_abs]
  set G := ((S + c • vecMulVec u u).map Complex.ofReal - z • 1)⁻¹
  set G₀ := (S.map Complex.ofReal - z • 1)⁻¹
  have hS' := hS.add (isHermitian_smul_vecMulVec_self c u)
  have hG₀ : ‖G₀‖ ≤ |z.im|⁻¹ := hS.map_ofReal.l2_opNorm_inv_sub_smul_one_le hz
  have hG : ‖G‖ ≤ |z.im|⁻¹ := hS'.map_ofReal.l2_opNorm_inv_sub_smul_one_le hz
  have hprod : ‖G₀ * K * G‖ ≤ |z.im|⁻¹ * ‖K‖ * |z.im|⁻¹ :=
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le G₀ K) (norm_nonneg G))).trans
      (by gcongr)
  have hq : ‖vecOfReal u ⬝ᵥ ((G₀ * K * G) *ᵥ vecOfReal u)‖ ≤
      (|z.im|⁻¹ * ‖K‖ * |z.im|⁻¹) * ‖WithLp.toLp 2 u‖ ^ 2 :=
    (norm_dotProduct_mulVec_vecOfReal_le _ u u).trans
      ((by ring : ‖G₀ * K * G‖ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 u‖ =
        ‖G₀ * K * G‖ * ‖WithLp.toLp 2 u‖ ^ 2).le.trans
        (mul_le_mul_of_nonneg_right hprod (sq_nonneg _)))
  calc
    |c| * ‖vecOfReal u ⬝ᵥ ((G₀ * K * G) *ᵥ vecOfReal u)‖
        ≤ |c| * ((|z.im|⁻¹ * ‖K‖ * |z.im|⁻¹) * ‖WithLp.toLp 2 u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hq (abs_nonneg c)
    _ = |c| * ‖K‖ * ‖WithLp.toLp 2 u‖ ^ 2 / z.im ^ 2 := by rw [← sq_abs z.im]; ring

/-- Unweighted trace perturbation bound `‖tr(G - G₀)‖ ≤ |c| * ‖u‖₂² / (Im z)²`. -/
theorem IsHermitian.norm_trace_inv_map_ofReal_add_smul_vecMulVec_sub_le {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (c : ℝ) (u : ι → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(((S + c • vecMulVec u u).map Complex.ofReal - z • 1)⁻¹ -
        (S.map Complex.ofReal - z • 1)⁻¹).trace‖ ≤
      |c| * ‖WithLp.toLp 2 u‖ ^ 2 / z.im ^ 2 := by
  have h1 := IsHermitian.norm_trace_mul_inv_map_ofReal_add_smul_vecMulVec_sub_le hS 1 c u hz
  rw [Matrix.one_mul] at h1
  refine h1.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg z.im))
  have hone : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  calc
    |c| * ‖(1 : Matrix ι ι ℂ)‖ * ‖WithLp.toLp 2 u‖ ^ 2
        ≤ |c| * 1 * ‖WithLp.toLp 2 u‖ ^ 2 := by gcongr
    _ = |c| * ‖WithLp.toLp 2 u‖ ^ 2 := by ring
end ShermanMorrison
end RankOnePerturbation

/-! ### 3. Symmetric rank-two sum and Woodbury resolvent identities -/

section RankTwoPerturbation

/-- Symmetric weighted sum of rank-two outer products
`∑ a, ξ a • (vecMulVec (y a) (x a) + vecMulVec (x a) (y a))`. -/
def symmetricRankTwoSum {α ι : Type*} [Fintype α] (ξ : α → ℝ) (x y : α → ι → ℝ) : Matrix ι ι ℝ :=
  ∑ a, ξ a • (vecMulVec (y a) (x a) + vecMulVec (x a) (y a))

theorem symmetricRankTwoSum_def {α ι : Type*} [Fintype α] (ξ : α → ℝ) (x y : α → ι → ℝ) :
    symmetricRankTwoSum ξ x y = ∑ a, ξ a • (vecMulVec (y a) (x a) + vecMulVec (x a) (y a)) := by rfl

@[simp, grind =]
theorem symmetricRankTwoSum_apply {α ι : Type*} [Fintype α] (ξ : α → ℝ) (x y : α → ι → ℝ)
    (i j : ι) : symmetricRankTwoSum ξ x y i j = ∑ a, ξ a * (y a i * x a j + x a i * y a j) := by
  simp [symmetricRankTwoSum_def, Matrix.sum_apply, vecMulVec_apply, mul_add]

/-- Leave-one-out symmetric rank-two sum omitting index `a`. -/
def symmetricRankTwoSumErase {α ι : Type*} [Fintype α] [DecidableEq α]
    (ξ : α → ℝ) (x y : α → ι → ℝ) (a : α) : Matrix ι ι ℝ :=
  ∑ b ∈ Finset.univ.erase a, ξ b • (vecMulVec (y b) (x b) + vecMulVec (x b) (y b))

theorem symmetricRankTwoSumErase_def {α ι : Type*} [Fintype α] [DecidableEq α]
    (ξ : α → ℝ) (x y : α → ι → ℝ) (a : α) :
    symmetricRankTwoSumErase ξ x y a =
      ∑ b ∈ Finset.univ.erase a, ξ b • (vecMulVec (y b) (x b) + vecMulVec (x b) (y b)) := by rfl

@[simp, grind =]
theorem symmetricRankTwoSumErase_apply {α ι : Type*} [Fintype α] [DecidableEq α]
    (ξ : α → ℝ) (x y : α → ι → ℝ) (a : α) (i j : ι) :
    symmetricRankTwoSumErase ξ x y a i j =
      ∑ b ∈ Finset.univ.erase a, ξ b * (y b i * x b j + x b i * y b j) := by
  simp [symmetricRankTwoSumErase_def, Matrix.sum_apply, vecMulVec_apply, mul_add]

private lemma isHermitian_smul_symmVecMulVec {ι : Type*} (c : ℝ) (u v : ι → ℝ) :
    (c • (vecMulVec v u + vecMulVec u v)).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, Matrix.smul_apply, Matrix.add_apply,
    vecMulVec_apply, smul_eq_mul]
  ring

/-- `symmetricRankTwoSum ξ x y` is Hermitian (symmetric). -/
theorem isHermitian_symmetricRankTwoSum {α ι : Type*} [Fintype α] (ξ : α → ℝ) (x y : α → ι → ℝ) :
    (symmetricRankTwoSum ξ x y).IsHermitian := by
  ext i j; simp only [conjTranspose_apply, star_trivial, symmetricRankTwoSum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `symmetricRankTwoSumErase ξ x y a` is Hermitian (symmetric). -/
theorem isHermitian_symmetricRankTwoSumErase {α ι : Type*} [Fintype α] [DecidableEq α]
    (ξ : α → ℝ) (x y : α → ι → ℝ) (a : α) :
    (symmetricRankTwoSumErase ξ x y a).IsHermitian := by
  ext i j; simp only [conjTranspose_apply, star_trivial, symmetricRankTwoSumErase_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Decomposition of `symmetricRankTwoSum` into `symmetricRankTwoSumErase` plus the `a`-th term. -/
theorem symmetricRankTwoSum_eq_erase_add {α ι : Type*} [Fintype α] [DecidableEq α]
    (ξ : α → ℝ) (x y : α → ι → ℝ) (a : α) :
    symmetricRankTwoSum ξ x y =
      symmetricRankTwoSumErase ξ x y a + ξ a • (vecMulVec (y a) (x a) + vecMulVec (x a) (y a)) := by
  rw [symmetricRankTwoSum_def, symmetricRankTwoSumErase_def, add_comm]
  exact (Finset.add_sum_erase Finset.univ
    (fun b ↦ ξ b • (vecMulVec (y b) (x b) + vecMulVec (x b) (y b))) (Finset.mem_univ a)).symm

section WoodburyRankTwo

variable {ι : Type*} [Fintype ι]

/-- Determinant denominator `(1 + c (u, G₀ v))² - c² (v, G₀ v) (u, G₀ u)` in the symmetric
rank-two Woodbury resolvent formula. -/
def rankTwoDenom (G₀ : Matrix ι ι ℂ) (c : ℝ) (u v : ι → ℝ) : ℂ :=
  (1 + (c : ℂ) * (vecOfReal u ⬝ᵥ (G₀ *ᵥ vecOfReal v))) ^ 2 -
    (c : ℂ) ^ 2 * (vecOfReal v ⬝ᵥ (G₀ *ᵥ vecOfReal v)) * (vecOfReal u ⬝ᵥ (G₀ *ᵥ vecOfReal u))

theorem rankTwoDenom_def (G₀ : Matrix ι ι ℂ) (c : ℝ) (u v : ι → ℝ) :
    rankTwoDenom G₀ c u v =
      (1 + (c : ℂ) * (vecOfReal u ⬝ᵥ (G₀ *ᵥ vecOfReal v))) ^ 2 -
        (c : ℂ) ^ 2 * (vecOfReal v ⬝ᵥ (G₀ *ᵥ vecOfReal v)) *
          (vecOfReal u ⬝ᵥ (G₀ *ᵥ vecOfReal u)) := by rfl

/-- When `G₀ᵀ = G₀`, `rankTwoDenom G₀ c u v` is symmetric in `u` and `v`. -/
theorem rankTwoDenom_comm {G₀ : Matrix ι ι ℂ} (hG₀ : G₀ᵀ = G₀) (c : ℝ) (u v : ι → ℝ) :
    rankTwoDenom G₀ c u v = rankTwoDenom G₀ c v u := by
  rw [rankTwoDenom_def, rankTwoDenom_def, dotProduct_mulVec_vecOfReal_symm hG₀ u v]; ring

variable [DecidableEq ι]

/-- Lower bound `1 / 2 ≤ (rankTwoDenom G₀ c u v).re` when `‖u‖₂² ≤ C₀`, `‖v‖₂² ≤ C₀`,
`z.im ≠ 0`, and `6 * |c| * C₀ ≤ |z.im|`. -/
theorem IsHermitian.re_rankTwoDenom_ge_half {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    {c C₀ : ℝ} {u v : ι → ℝ} (hu : ‖WithLp.toLp 2 u‖ ^ 2 ≤ C₀)
    (hv : ‖WithLp.toLp 2 v‖ ^ 2 ≤ C₀) {z : ℂ} (hz : z.im ≠ 0) (hη : 6 * |c| * C₀ ≤ |z.im|) :
    1 / 2 ≤ (rankTwoDenom (S.map Complex.ofReal - z • 1)⁻¹ c u v).re := by
  set G₀ := (S.map Complex.ofReal - z • 1)⁻¹
  have hG₀ : ‖G₀‖ ≤ |z.im|⁻¹ := hS.map_ofReal.l2_opNorm_inv_sub_smul_one_le hz
  have huv_prod : ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ ≤ C₀ := by
    nlinarith [norm_nonneg (WithLp.toLp 2 u), norm_nonneg (WithLp.toLp 2 v),
      sq_nonneg (‖WithLp.toLp 2 u‖ - ‖WithLp.toLp 2 v‖)]
  have hform (w₁ w₂ : ι → ℝ) (hw : ‖WithLp.toLp 2 w₁‖ * ‖WithLp.toLp 2 w₂‖ ≤ C₀) :
      ‖(c : ℂ) * (vecOfReal w₁ ⬝ᵥ (G₀ *ᵥ vecOfReal w₂))‖ ≤ |c| * C₀ / |z.im| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb := norm_dotProduct_mulVec_vecOfReal_le G₀ w₁ w₂
    rw [mul_assoc] at hb
    exact ((mul_le_mul_of_nonneg_left hb (abs_nonneg c)).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul hG₀ hw (by positivity) (inv_nonneg.mpr (abs_nonneg _)))
        (abs_nonneg c))).trans_eq (by ring)
  set a := (c : ℂ) * (vecOfReal u ⬝ᵥ (G₀ *ᵥ vecOfReal v))
  set b₁ := (c : ℂ) * (vecOfReal v ⬝ᵥ (G₀ *ᵥ vecOfReal v))
  set b₂ := (c : ℂ) * (vecOfReal u ⬝ᵥ (G₀ *ᵥ vecOfReal u))
  set t := |c| * C₀ / |z.im|
  have ha : ‖a‖ ≤ t := hform u v huv_prod
  have hb₁ : ‖b₁‖ ≤ t := hform v v (by simpa [sq] using hv)
  have hb₂ : ‖b₂‖ ≤ t := hform u u (by simpa [sq] using hu)
  have ht_nonneg : 0 ≤ t := by have hC₀ : 0 ≤ C₀ := (sq_nonneg _).trans hu; positivity
  have ht_le : t ≤ 1 / 6 := by dsimp only [t]; rw [div_le_iff₀ (abs_pos.mpr hz)]; linarith
  have hexp : rankTwoDenom G₀ c u v = 1 + (2 * a + a ^ 2 - b₁ * b₂) := by
    rw [rankTwoDenom_def]; dsimp only [a, b₁, b₂]; ring
  have hrem : ‖2 * a + a ^ 2 - b₁ * b₂‖ ≤ 1 / 2 := by
    calc
      ‖2 * a + a ^ 2 - b₁ * b₂‖ ≤ (‖(2 : ℂ) * a‖ + ‖a ^ 2‖) + ‖b₁‖ * ‖b₂‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_mul _ _).le)
      _ = 2 * ‖a‖ + ‖a‖ ^ 2 + ‖b₁‖ * ‖b₂‖ := by simp [norm_pow]
      _ ≤ 2 * t + t ^ 2 + t * t := by gcongr
      _ ≤ 1 / 2 := by nlinarith
  have hre_ge := neg_le_of_abs_le (Complex.abs_re_le_norm (2 * a + a ^ 2 - b₁ * b₂))
  rw [hexp, Complex.add_re, Complex.one_re]; linarith

/-- Lower bound `1 / 2 ≤ ‖rankTwoDenom G₀ c u v‖` under the spectral-height condition. -/
theorem IsHermitian.norm_rankTwoDenom_ge_half {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    {c C₀ : ℝ} {u v : ι → ℝ} (hu : ‖WithLp.toLp 2 u‖ ^ 2 ≤ C₀)
    (hv : ‖WithLp.toLp 2 v‖ ^ 2 ≤ C₀) {z : ℂ} (hz : z.im ≠ 0) (hη : 6 * |c| * C₀ ≤ |z.im|) :
    1 / 2 ≤ ‖rankTwoDenom (S.map Complex.ofReal - z • 1)⁻¹ c u v‖ :=
  (IsHermitian.re_rankTwoDenom_ge_half hS hu hv hz hη).trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))

/-- Nonvanishing `rankTwoDenom G₀ c u v ≠ 0` under the spectral-height condition. -/
theorem IsHermitian.rankTwoDenom_ne_zero {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    {c C₀ : ℝ} {u v : ι → ℝ} (hu : ‖WithLp.toLp 2 u‖ ^ 2 ≤ C₀)
    (hv : ‖WithLp.toLp 2 v‖ ^ 2 ≤ C₀) {z : ℂ} (hz : z.im ≠ 0) (hη : 6 * |c| * C₀ ≤ |z.im|) :
    rankTwoDenom (S.map Complex.ofReal - z • 1)⁻¹ c u v ≠ 0 :=
  norm_pos_iff.mp (by linarith [IsHermitian.norm_rankTwoDenom_ge_half hS hu hv hz hη])

/-- Exact Woodbury vector identity for the resolvent of `S + c • (v uᵀ + u vᵀ)` applied to
`vecOfReal u` whenever `rankTwoDenom G₀ c u v ≠ 0`. -/
theorem IsHermitian.inv_map_ofReal_add_smul_symmVecMulVec_mulVec {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (c : ℝ) (u v : ι → ℝ) {z : ℂ} (hz : z.im ≠ 0)
    (hden : rankTwoDenom (S.map Complex.ofReal - z • 1)⁻¹ c u v ≠ 0) :
    ((S + c • (vecMulVec v u + vecMulVec u v)).map Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal u =
      (rankTwoDenom (S.map Complex.ofReal - z • 1)⁻¹ c u v)⁻¹ •
        ((1 + (c : ℂ) * (vecOfReal u ⬝ᵥ ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal v))) •
            ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal u) -
          ((c : ℂ) * (vecOfReal u ⬝ᵥ ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal u))) •
            ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal v)) := by
  set A₀ := S.map Complex.ofReal - z • 1; set G₀ := A₀⁻¹
  set u' := vecOfReal u; set v' := vecOfReal v
  set P : Matrix ι ι ℂ := (c : ℂ) • (vecMulVec v' u' + vecMulVec u' v')
  have hmap : (S + c • (vecMulVec v u + vecMulVec u v)).map Complex.ofReal - z • 1 = A₀ + P := by
    ext i j; simp [A₀, P, u', v', vecMulVec_apply]; ring
  rw [hmap]
  have hS' := hS.add (isHermitian_smul_symmVecMulVec c u v)
  have hU₀ := isUnit_iff_isUnit_det _ |>.mp (hS.map_ofReal.isUnit_sub_smul_one_of_im_ne_zero hz)
  have hU₁ : IsUnit (A₀ + P).det := by
    rw [← hmap]
    exact isUnit_iff_isUnit_det _ |>.mp (hS'.map_ofReal.isUnit_sub_smul_one_of_im_ne_zero hz)
  have hsymm : v' ⬝ᵥ (G₀ *ᵥ u') = u' ⬝ᵥ (G₀ *ᵥ v') :=
    dotProduct_mulVec_vecOfReal_symm (IsHermitian.transpose_inv_map_ofReal_sub_smul_one hS z) v u
  have hvv (a b w : ι → ℂ) : vecMulVec a b *ᵥ w = (b ⬝ᵥ w) • a := by
    ext i; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hact_u : (A₀ + P) *ᵥ (G₀ *ᵥ u') =
      (1 + (c : ℂ) * (u' ⬝ᵥ (G₀ *ᵥ v'))) • u' + ((c : ℂ) * (u' ⬝ᵥ (G₀ *ᵥ u'))) • v' := by
    rw [add_mulVec, mulVec_mulVec, mul_nonsing_inv A₀ hU₀, one_mulVec]
    dsimp only [P]; rw [Matrix.smul_mulVec, add_mulVec, hvv, hvv, hsymm]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hact_v : (A₀ + P) *ᵥ (G₀ *ᵥ v') =
      ((c : ℂ) * (v' ⬝ᵥ (G₀ *ᵥ v'))) • u' + (1 + (c : ℂ) * (u' ⬝ᵥ (G₀ *ᵥ v'))) • v' := by
    rw [add_mulVec, mulVec_mulVec, mul_nonsing_inv A₀ hU₀, one_mulVec]
    dsimp only [P]; rw [Matrix.smul_mulVec, add_mulVec, hvv, hvv]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  set rhs_num := (1 + (c : ℂ) * (u' ⬝ᵥ (G₀ *ᵥ v'))) • (G₀ *ᵥ u') -
    ((c : ℂ) * (u' ⬝ᵥ (G₀ *ᵥ u'))) • (G₀ *ᵥ v')
  have hkey : (A₀ + P) *ᵥ rhs_num = rankTwoDenom G₀ c u v • u' := by
    dsimp only [rhs_num]
    rw [mulVec_sub, mulVec_smul, mulVec_smul, hact_u, hact_v, rankTwoDenom_def]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hinv_eq : rhs_num = rankTwoDenom G₀ c u v • ((A₀ + P)⁻¹ *ᵥ u') := by
    rw [← one_mulVec rhs_num, ← nonsing_inv_mul _ hU₁, ← mulVec_mulVec, hkey, mulVec_smul]
  rw [hinv_eq, smul_smul, inv_mul_cancel₀ hden, one_smul]

/-- Exact Woodbury bilinear form identity for `(v, K G u)` under a symmetric rank-two update. -/
theorem IsHermitian.dotProduct_mul_inv_map_ofReal_add_smul_symmVecMulVec {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (K : Matrix ι ι ℂ) (c : ℝ) (u v : ι → ℝ) {z : ℂ} (hz : z.im ≠ 0)
    (hden : rankTwoDenom (S.map Complex.ofReal - z • 1)⁻¹ c u v ≠ 0) :
    vecOfReal v ⬝ᵥ
        ((K * ((S + c • (vecMulVec v u + vecMulVec u v)).map Complex.ofReal - z • 1)⁻¹) *ᵥ
          vecOfReal u) =
      ((vecOfReal v ⬝ᵥ ((K * (S.map Complex.ofReal - z • 1)⁻¹) *ᵥ vecOfReal u)) *
          (1 + (c : ℂ) * (vecOfReal u ⬝ᵥ ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal v))) -
        (c : ℂ) * (vecOfReal v ⬝ᵥ ((K * (S.map Complex.ofReal - z • 1)⁻¹) *ᵥ vecOfReal v)) *
          (vecOfReal u ⬝ᵥ ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal u))) /
        rankTwoDenom (S.map Complex.ofReal - z • 1)⁻¹ c u v := by
  rw [← mulVec_mulVec, IsHermitian.inv_map_ofReal_add_smul_symmVecMulVec_mulVec hS c u v hz hden,
    mulVec_smul, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec,
    dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Scaled Woodbury bilinear form identity for `c * (v, K G u)` under a symmetric rank-two
update. -/
theorem IsHermitian.mul_dotProduct_mul_inv_map_ofReal_add_smul_symmVecMulVec {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (K : Matrix ι ι ℂ) (c : ℝ) (u v : ι → ℝ) {z : ℂ} (hz : z.im ≠ 0)
    (hden : rankTwoDenom (S.map Complex.ofReal - z • 1)⁻¹ c u v ≠ 0) :
    (c : ℂ) * (vecOfReal v ⬝ᵥ
        ((K * ((S + c • (vecMulVec v u + vecMulVec u v)).map Complex.ofReal - z • 1)⁻¹) *ᵥ
          vecOfReal u)) =
      ((c : ℂ) * (vecOfReal v ⬝ᵥ ((K * (S.map Complex.ofReal - z • 1)⁻¹) *ᵥ vecOfReal u)) *
          (1 + (c : ℂ) * (vecOfReal u ⬝ᵥ ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal v))) -
        (c : ℂ) ^ 2 * (vecOfReal v ⬝ᵥ ((K * (S.map Complex.ofReal - z • 1)⁻¹) *ᵥ vecOfReal v)) *
          (vecOfReal u ⬝ᵥ ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ vecOfReal u))) /
        rankTwoDenom (S.map Complex.ofReal - z • 1)⁻¹ c u v := by
  rw [IsHermitian.dotProduct_mul_inv_map_ofReal_add_smul_symmVecMulVec hS K c u v hz hden]; ring

/-- Weighted trace perturbation bound
`‖tr(K (G - G₀))‖ ≤ 2 * |c| * ‖K‖ * ‖u‖₂ * ‖v‖₂ / (Im z)²` for a symmetric rank-two update. -/
theorem IsHermitian.norm_trace_mul_inv_map_ofReal_add_smul_symmVecMulVec_sub_le {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (K : Matrix ι ι ℂ) (c : ℝ) (u v : ι → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(K * (((S + c • (vecMulVec v u + vecMulVec u v)).map Complex.ofReal - z • 1)⁻¹ -
        (S.map Complex.ofReal - z • 1)⁻¹)).trace‖ ≤
      2 * |c| * ‖K‖ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ / z.im ^ 2 := by
  have hS' := hS.add (isHermitian_smul_symmVecMulVec c u v)
  have hres := hS'.map_ofReal.inv_sub_smul_one_sub_inv_sub_smul_one hS.map_ofReal hz hz
  have hdiff : S.map Complex.ofReal -
      (S + c • (vecMulVec v u + vecMulVec u v)).map Complex.ofReal =
      -(c : ℂ) • (vecMulVec (vecOfReal v) (vecOfReal u) +
        vecMulVec (vecOfReal u) (vecOfReal v)) := by ext i j; simp [vecMulVec_apply]; ring
  rw [sub_self, zero_smul, add_zero, hdiff] at hres
  set G := ((S + c • (vecMulVec v u + vecMulVec u v)).map Complex.ofReal - z • 1)⁻¹
  set G₀ := (S.map Complex.ofReal - z • 1)⁻¹
  have htr : (K * (G - G₀)).trace =
      -(c : ℂ) * (vecOfReal u ⬝ᵥ ((G₀ * K * G) *ᵥ vecOfReal v) +
        vecOfReal v ⬝ᵥ ((G₀ * K * G) *ᵥ vecOfReal u)) := by
    rw [hres]
    have hmat : K * (G * (-(c : ℂ) • (vecMulVec (vecOfReal v) (vecOfReal u) +
        vecMulVec (vecOfReal u) (vecOfReal v))) * G₀) =
        -(c : ℂ) • ((K * G) * (vecMulVec (vecOfReal v) (vecOfReal u) * G₀) +
          (K * G) * (vecMulVec (vecOfReal u) (vecOfReal v) * G₀)) := by
      simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [hmat, trace_smul, smul_eq_mul, trace_add,
      trace_mul_comm (K * G) (vecMulVec (vecOfReal v) (vecOfReal u) * G₀),
      trace_mul_comm (K * G) (vecMulVec (vecOfReal u) (vecOfReal v) * G₀),
      Matrix.mul_assoc, Matrix.mul_assoc,
      trace_mul_comm (vecMulVec (vecOfReal v) (vecOfReal u)),
      trace_mul_comm (vecMulVec (vecOfReal u) (vecOfReal v)),
      ← Matrix.mul_assoc G₀ K G, trace_mul_vecMulVec, trace_mul_vecMulVec]
  have hG₀ : ‖G₀‖ ≤ |z.im|⁻¹ := hS.map_ofReal.l2_opNorm_inv_sub_smul_one_le hz
  have hG : ‖G‖ ≤ |z.im|⁻¹ := hS'.map_ofReal.l2_opNorm_inv_sub_smul_one_le hz
  have hprod : ‖G₀ * K * G‖ ≤ |z.im|⁻¹ * ‖K‖ * |z.im|⁻¹ :=
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le G₀ K) (norm_nonneg G))).trans
      (by gcongr)
  have hterm1 : ‖vecOfReal u ⬝ᵥ ((G₀ * K * G) *ᵥ vecOfReal v)‖ ≤
      (|z.im|⁻¹ * ‖K‖ * |z.im|⁻¹) * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ :=
    (norm_dotProduct_mulVec_vecOfReal_le _ u v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)) (norm_nonneg _))
  have hterm2 : ‖vecOfReal v ⬝ᵥ ((G₀ * K * G) *ᵥ vecOfReal u)‖ ≤
      (|z.im|⁻¹ * ‖K‖ * |z.im|⁻¹) * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
    have hb := (norm_dotProduct_mulVec_vecOfReal_le _ v u).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)) (norm_nonneg _))
    linarith
  rw [htr, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  calc
    |c| * ‖vecOfReal u ⬝ᵥ ((G₀ * K * G) *ᵥ vecOfReal v) +
        vecOfReal v ⬝ᵥ ((G₀ * K * G) *ᵥ vecOfReal u)‖
        ≤ |c| * (‖vecOfReal u ⬝ᵥ ((G₀ * K * G) *ᵥ vecOfReal v)‖ +
            ‖vecOfReal v ⬝ᵥ ((G₀ * K * G) *ᵥ vecOfReal u)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg c)
    _ ≤ |c| * (2 * ((|z.im|⁻¹ * ‖K‖ * |z.im|⁻¹) * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖)) := by
      gcongr; linarith
    _ = 2 * |c| * ‖K‖ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ / z.im ^ 2 := by
      rw [← sq_abs z.im]; ring

/-- Unweighted trace perturbation bound
`‖tr(G - G₀)‖ ≤ 2 * |c| * ‖u‖₂ * ‖v‖₂ / (Im z)²` for a symmetric rank-two update. -/
theorem IsHermitian.norm_trace_inv_map_ofReal_add_smul_symmVecMulVec_sub_le {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (c : ℝ) (u v : ι → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(((S + c • (vecMulVec v u + vecMulVec u v)).map Complex.ofReal - z • 1)⁻¹ -
        (S.map Complex.ofReal - z • 1)⁻¹).trace‖ ≤
      2 * |c| * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ / z.im ^ 2 := by
  have h1 := IsHermitian.norm_trace_mul_inv_map_ofReal_add_smul_symmVecMulVec_sub_le hS 1 c u v hz
  rw [Matrix.one_mul] at h1
  refine h1.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg z.im))
  have hone : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hprod : 0 ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by positivity
  calc
    2 * |c| * ‖(1 : Matrix ι ι ℂ)‖ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖
        = 2 * |c| * ‖(1 : Matrix ι ι ℂ)‖ * (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) := by ring
    _ ≤ 2 * |c| * 1 * (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) := by gcongr
    _ = 2 * |c| * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by ring
end WoodburyRankTwo
end RankTwoPerturbation

end Papers.arxiv_2103_03204

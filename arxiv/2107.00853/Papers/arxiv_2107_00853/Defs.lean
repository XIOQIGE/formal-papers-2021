module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov, Hao Lu, Dmitrii Minenkov, Sergey Troshin, Daniil
Yudakov, and Danila Zaev, "Adaptive Regularized Zero-Forcing Beamforming in Massive MIMO with
Multi-Antenna Users", arXiv:2107.00853 (v6), https://arxiv.org/abs/2107.00853. Original paper
copyright (c) 2021-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Multi-User MIMO Channel Model and Reduced SVD Decomposition

Foundational definitions and structural lemmas for the multi-user massive MIMO downlink linear
broadcast system with multi-antenna user equipment (UE), following Section 2.1 (`\label{sec_model}`
and `\label{sec_SVD}`) and Algorithm 1 of Bobrov, Chinyaev, Kuznetsov, Lu,
Minenkov, Troshin, Yudakov, and Zaev (`arXiv:2107.00853v6`).

## Main declarations

- **Antenna and stream counts**: `Papers.arxiv_2107_00853.totalAntennas`,
  `Papers.arxiv_2107_00853.totalAntennas_def`, `Papers.arxiv_2107_00853.card_sigma_fin`,
  `Papers.arxiv_2107_00853.totalAntennas_le_of_le`.
- **Block concatenations and linear MIMO model**:
  `Papers.arxiv_2107_00853.rowStackChannel` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.conjTranspose_rowStackChannel`,
  `Papers.arxiv_2107_00853.colStackPrecoder` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.conjTranspose_colStackPrecoder`,
  `Papers.arxiv_2107_00853.extractUserPrecoder` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.colStackPrecoder_extractUserPrecoder`,
  `Papers.arxiv_2107_00853.extractUserPrecoder_colStackPrecoder`,
  `Papers.arxiv_2107_00853.extractUserChannel` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.rowStackChannel_extractUserChannel`,
  `Papers.arxiv_2107_00853.extractUserChannel_rowStackChannel`,
  `Papers.arxiv_2107_00853.mimoOutput` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.mimoOutput_block_apply`.
- **Per-user reduced SVD**: `Papers.arxiv_2107_00853.IsUserReducedSVD`,
  `Papers.arxiv_2107_00853.isUserReducedSVD_def`,
  `Papers.arxiv_2107_00853.isUserReducedSVD_iff`,
  `Papers.arxiv_2107_00853.conjTranspose_mul_self_eq_one`,
  `Papers.arxiv_2107_00853.mul_conjTranspose_eq_one`,
  `Papers.arxiv_2107_00853.IsUserReducedSVD.row_normSq_eq_one`,
  `Papers.arxiv_2107_00853.exists_isUserReducedSVD`.
- **Global channel decomposition and inter-layer correlation**:
  `Papers.arxiv_2107_00853.globalLeftUnitary` (`_def`, `_apply_eq`, `_apply_ne`),
  `Papers.arxiv_2107_00853.conjTranspose_globalLeftUnitary`,
  `Papers.arxiv_2107_00853.globalLeftUnitary_mem_unitaryGroup`,
  `Papers.arxiv_2107_00853.globalSingMatrix` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.globalSingMatrix_eq_blockDiagonal'`,
  `Papers.arxiv_2107_00853.interLayerCorr` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.interLayerCorr_isHermitian`,
  `Papers.arxiv_2107_00853.mainChannelDecomposition`.
- **Optimization convergence tolerances**: `Papers.arxiv_2107_00853.OptTolerances`.
- **Concrete 2-user, 4-transmit-antenna witness**: `Papers.arxiv_2107_00853.witnessR`,
  `Papers.arxiv_2107_00853.witnessL`, `Papers.arxiv_2107_00853.witnessSing`,
  `Papers.arxiv_2107_00853.witnessU`, `Papers.arxiv_2107_00853.witnessV`,
  `Papers.arxiv_2107_00853.witnessH`, `Papers.arxiv_2107_00853.witness_isUserReducedSVD`,
  `Papers.arxiv_2107_00853.witness_mainChannelDecomposition`,
  `Papers.arxiv_2107_00853.witness_interLayerCorr_ne_zero`.

## Source correspondence

Corresponds to `interacttfssample_cond.tex` (`arXiv:2107.00853v6`):
- Section 2.1 (`\label{sec_model}`, lines 107–175): `totalAntennas`, `rowStackChannel`,
  `colStackPrecoder`, `extractUserPrecoder`, `extractUserChannel`, `mimoOutput`, and
  `mimoOutput_block_apply` (`\eqref{model}`).
- Section 2.1.1 (`\label{sec_SVD}`, lines 181–217): `IsUserReducedSVD`,
  `IsUserReducedSVD.row_normSq_eq_one`, and `exists_isUserReducedSVD` (`\eqref{User k SVD}`).
- Section 2.1.1 (`\label{lem_decomposition}`, lines 191–206): `globalLeftUnitary`,
  `globalSingMatrix`, `interLayerCorr`, and `mainChannelDecomposition` (Lemma 2.1).
- Section 2.3.3 (`\label{OPT Scheme}`, lines 793–795): `OptTolerances`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_00853

open scoped ComplexConjugate Matrix

/-! ### Total antenna and stream counts -/

section Counts

/-- Total number of receive antennas (or data streams) summed across `K` users. -/
def totalAntennas {K : ℕ} (R : Fin K → ℕ) : ℕ :=
  ∑ k : Fin K, R k

/-- Definitional equality for `totalAntennas`. -/
theorem totalAntennas_def {K : ℕ} (R : Fin K → ℕ) :
    totalAntennas R = ∑ k : Fin K, R k := rfl

/-- The cardinality of the sigma type `Σ k : Fin K, Fin (R k)` equals `totalAntennas R`. -/
theorem card_sigma_fin {K : ℕ} (R : Fin K → ℕ) :
    Fintype.card (Σ k : Fin K, Fin (R k)) = totalAntennas R := by
  rw [Fintype.card_sigma, totalAntennas_def]
  simp

/-- Pointwise dominance of per-user counts implies dominance of total counts (`L ≤ R`). -/
theorem totalAntennas_le_of_le {K : ℕ} {L R : Fin K → ℕ} (hLR : ∀ k, L k ≤ R k) :
    totalAntennas L ≤ totalAntennas R := by
  simpa only [totalAntennas_def] using Finset.sum_le_sum fun k _ ↦ hLR k

end Counts

/-! ### Block concatenations and linear MIMO broadcast channel -/

section BlockSystem

/-- Row-wise concatenation `H = [H₁; ...; H_K]` of per-user downlink channel matrices
`H k : Matrix (Fin (R k)) (Fin T) ℂ`. -/
def rowStackChannel {K T : ℕ} {R : Fin K → ℕ}
    (H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ) :
    Matrix (Σ k : Fin K, Fin (R k)) (Fin T) ℂ :=
  Matrix.of fun ⟨k, r⟩ t ↦ H k r t

/-- Definitional equality for `rowStackChannel`. -/
theorem rowStackChannel_def {K T : ℕ} {R : Fin K → ℕ}
    (H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ) :
    rowStackChannel H = Matrix.of fun ⟨k, r⟩ t ↦ H k r t := rfl

/-- Entrywise evaluation of `rowStackChannel`. -/
@[simp, grind =]
theorem rowStackChannel_apply {K T : ℕ} {R : Fin K → ℕ}
    (H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ)
    (kr : Σ k : Fin K, Fin (R k)) (t : Fin T) :
    rowStackChannel H kr t = H kr.1 kr.2 t := rfl

/-- Column-wise concatenation `W = (W₁, ..., W_K)` of per-user precoding matrices
`W k : Matrix (Fin T) (Fin (L k)) ℂ`. -/
def colStackPrecoder {K T : ℕ} {L : Fin K → ℕ}
    (W : ∀ k : Fin K, Matrix (Fin T) (Fin (L k)) ℂ) :
    Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ :=
  Matrix.of fun t ⟨k, l⟩ ↦ W k t l

/-- Definitional equality for `colStackPrecoder`. -/
theorem colStackPrecoder_def {K T : ℕ} {L : Fin K → ℕ}
    (W : ∀ k : Fin K, Matrix (Fin T) (Fin (L k)) ℂ) :
    colStackPrecoder W = Matrix.of fun t ⟨k, l⟩ ↦ W k t l := rfl

/-- Entrywise evaluation of `colStackPrecoder`. -/
@[simp, grind =]
theorem colStackPrecoder_apply {K T : ℕ} {L : Fin K → ℕ}
    (W : ∀ k : Fin K, Matrix (Fin T) (Fin (L k)) ℂ)
    (t : Fin T) (kl : Σ k : Fin K, Fin (L k)) :
    colStackPrecoder W t kl = W kl.1 t kl.2 := rfl

/-- Conjugate transpose turns a row-stacked channel into a column-stacked matrix. -/
@[simp, grind =]
theorem conjTranspose_rowStackChannel {K T : ℕ} {R : Fin K → ℕ}
    (H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ) :
    (rowStackChannel H)ᴴ = colStackPrecoder fun k ↦ (H k)ᴴ := by
  ext t ⟨k, r⟩
  simp

/-- Conjugate transpose turns a column-stacked precoder into a row-stacked matrix. -/
@[simp, grind =]
theorem conjTranspose_colStackPrecoder {K T : ℕ} {L : Fin K → ℕ}
    (W : ∀ k : Fin K, Matrix (Fin T) (Fin (L k)) ℂ) :
    (colStackPrecoder W)ᴴ = rowStackChannel fun k ↦ (W k)ᴴ := by
  ext ⟨k, l⟩ t
  simp

/-- Extract the `k`-th user's precoding block `W_k` from a global precoding matrix `W`. -/
def extractUserPrecoder {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ) (k : Fin K) :
    Matrix (Fin T) (Fin (L k)) ℂ :=
  Matrix.of fun t l ↦ W t ⟨k, l⟩

/-- Definitional equality for `extractUserPrecoder`. -/
theorem extractUserPrecoder_def {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ) (k : Fin K) :
    extractUserPrecoder W k = Matrix.of fun t l ↦ W t ⟨k, l⟩ := rfl

/-- Entrywise evaluation of `extractUserPrecoder`. -/
@[simp, grind =]
theorem extractUserPrecoder_apply {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ) (k : Fin K)
    (t : Fin T) (l : Fin (L k)) :
    extractUserPrecoder W k t l = W t ⟨k, l⟩ := rfl

/-- Column-stacking extracted user precoders recovers the original global precoder. -/
@[simp]
theorem colStackPrecoder_extractUserPrecoder {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ) :
    colStackPrecoder (extractUserPrecoder W) = W := by
  ext t ⟨k, l⟩
  simp

/-- Extracting user `k`'s precoder from a column-stacked family recovers `W k`. -/
@[simp]
theorem extractUserPrecoder_colStackPrecoder {K T : ℕ} {L : Fin K → ℕ}
    (W : ∀ k : Fin K, Matrix (Fin T) (Fin (L k)) ℂ) (k : Fin K) :
    extractUserPrecoder (colStackPrecoder W) k = W k := by
  ext t l
  simp

/-- Extract the `k`-th user's channel block `H_k` from a global channel matrix `H`. -/
def extractUserChannel {K T : ℕ} {R : Fin K → ℕ}
    (H : Matrix (Σ k : Fin K, Fin (R k)) (Fin T) ℂ) (k : Fin K) :
    Matrix (Fin (R k)) (Fin T) ℂ :=
  Matrix.of fun r t ↦ H ⟨k, r⟩ t

/-- Definitional equality for `extractUserChannel`. -/
theorem extractUserChannel_def {K T : ℕ} {R : Fin K → ℕ}
    (H : Matrix (Σ k : Fin K, Fin (R k)) (Fin T) ℂ) (k : Fin K) :
    extractUserChannel H k = Matrix.of fun r t ↦ H ⟨k, r⟩ t := rfl

/-- Entrywise evaluation of `extractUserChannel`. -/
@[simp, grind =]
theorem extractUserChannel_apply {K T : ℕ} {R : Fin K → ℕ}
    (H : Matrix (Σ k : Fin K, Fin (R k)) (Fin T) ℂ) (k : Fin K)
    (r : Fin (R k)) (t : Fin T) :
    extractUserChannel H k r t = H ⟨k, r⟩ t := rfl

/-- Row-stacking extracted user channels recovers the original global channel. -/
@[simp]
theorem rowStackChannel_extractUserChannel {K T : ℕ} {R : Fin K → ℕ}
    (H : Matrix (Σ k : Fin K, Fin (R k)) (Fin T) ℂ) :
    rowStackChannel (extractUserChannel H) = H := by
  ext ⟨k, r⟩ t
  simp

/-- Extracting user `k`'s channel from a row-stacked family recovers `H k`. -/
@[simp]
theorem extractUserChannel_rowStackChannel {K T : ℕ} {R : Fin K → ℕ}
    (H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ) (k : Fin K) :
    extractUserChannel (rowStackChannel H) k = H k := by
  ext r t
  simp

/-- Linear multi-user MIMO broadcast channel output `r = G (H W x + n)`. -/
def mimoOutput {ιR ιL : Type*} [Fintype ιR] [Fintype ιL] {T : ℕ}
    (G : Matrix ιL ιR ℂ) (H : Matrix ιR (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ)
    (x : ιL → ℂ) (n : ιR → ℂ) : ιL → ℂ :=
  G *ᵥ (H *ᵥ (W *ᵥ x) + n)

/-- Definitional equality for `mimoOutput`. -/
theorem mimoOutput_def {ιR ιL : Type*} [Fintype ιR] [Fintype ιL] {T : ℕ}
    (G : Matrix ιL ιR ℂ) (H : Matrix ιR (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ)
    (x : ιL → ℂ) (n : ιR → ℂ) :
    mimoOutput G H W x n = G *ᵥ (H *ᵥ (W *ᵥ x) + n) := rfl

/-- Coordinate evaluation of `mimoOutput`. -/
@[simp, grind =]
theorem mimoOutput_apply {ιR ιL : Type*} [Fintype ιR] [Fintype ιL] {T : ℕ}
    (G : Matrix ιL ιR ℂ) (H : Matrix ιR (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ)
    (x : ιL → ℂ) (n : ιR → ℂ) (l : ιL) :
    mimoOutput G H W x n l = (G *ᵥ (H *ᵥ (W *ᵥ x) + n)) l := rfl

/-- Block decomposition of `mimoOutput` into desired user signal, inter-user interference, and
filtered receiver noise for block-diagonal detection `G = bdiag(G₁, ..., G_K)`, row-stacked
channel `H = [H₁; ...; H_K]`, and column-stacked precoder `W = (W₁, ..., W_K)`. -/
theorem mimoOutput_block_apply {K T : ℕ} {R L : Fin K → ℕ}
    (GBlk : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (R k)) ℂ)
    (HBlk : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ)
    (WBlk : ∀ k : Fin K, Matrix (Fin T) (Fin (L k)) ℂ)
    (x : (Σ k : Fin K, Fin (L k)) → ℂ) (n : (Σ k : Fin K, Fin (R k)) → ℂ)
    (k : Fin K) (l : Fin (L k)) :
    mimoOutput (Matrix.blockDiagonal' GBlk) (rowStackChannel HBlk)
        (colStackPrecoder WBlk) x n ⟨k, l⟩ =
      (GBlk k *ᵥ (HBlk k *ᵥ (WBlk k *ᵥ fun l' ↦ x ⟨k, l'⟩) +
        HBlk k *ᵥ (∑ j : Fin K with j ≠ k, WBlk j *ᵥ fun l' ↦ x ⟨j, l'⟩) +
        fun r ↦ n ⟨k, r⟩)) l := by
  rw [mimoOutput_apply, Matrix.mulVec_apply, dotProduct, Fintype.sum_sigma]
  simp only [Matrix.row_apply]
  rw [Fintype.sum_eq_single k (fun k' hk' ↦ Finset.sum_eq_zero fun r _ ↦ by
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk'.symm, zero_mul])]
  simp only [Matrix.blockDiagonal'_apply_eq]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg (GBlk k l r * ·) ?_
  have htx : (colStackPrecoder WBlk *ᵥ x) =
      (WBlk k *ᵥ fun l' ↦ x ⟨k, l'⟩) +
        ∑ j : Fin K with j ≠ k, WBlk j *ᵥ fun l' ↦ x ⟨j, l'⟩ := by
    ext t
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Fintype.sum_sigma,
      colStackPrecoder_apply, Pi.add_apply, Finset.sum_apply]
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ ∑ l' : Fin (L j), WBlk j t l' * x ⟨j, l'⟩) (Finset.mem_univ k),
      ← Finset.filter_ne']
  have htx_t : ∀ t, (∑ x_1, colStackPrecoder WBlk t x_1 * x x_1) =
      (WBlk k *ᵥ fun l' ↦ x ⟨k, l'⟩) t +
        (∑ j : Fin K with j ≠ k, WBlk j *ᵥ fun l' ↦ x ⟨j, l'⟩) t := by
    intro t
    simpa [Matrix.mulVec_apply, dotProduct, Matrix.row_apply] using congr_fun htx t
  simp only [Pi.add_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply, rowStackChannel_apply]
  simp_rw [htx_t, mul_add, Finset.sum_add_distrib]
  simp [Matrix.mulVec_apply, dotProduct]

end BlockSystem

/-! ### Per-user reduced Singular Value Decomposition -/

section ReducedSVD

/-- Predicate asserting that `(Uk, sk, Vk)` is a reduced Singular Value Decomposition of user `k`'s
channel matrix `Hk : Matrix (Fin r) (Fin T) ℂ`: `Hk = Ukᴴ * diagonal sk * Vk`, where `Uk` is
unitary (`r × r`), `sk` has nonnegative nonincreasing entries, and `Vk` has orthonormal rows
(`Vk * Vkᴴ = 1`). -/
def IsUserReducedSVD {r T : ℕ} (Hk : Matrix (Fin r) (Fin T) ℂ)
    (Uk : Matrix (Fin r) (Fin r) ℂ) (sk : Fin r → ℝ)
    (Vk : Matrix (Fin r) (Fin T) ℂ) : Prop :=
  Uk ∈ Matrix.unitaryGroup (Fin r) ℂ ∧
    (∀ i, 0 ≤ sk i) ∧
    Antitone sk ∧
    Vk * Vkᴴ = 1 ∧
    Hk = Ukᴴ * Matrix.diagonal (fun i ↦ (sk i : ℂ)) * Vk

/-- Definitional equality for `IsUserReducedSVD`. -/
theorem isUserReducedSVD_def {r T : ℕ} (Hk : Matrix (Fin r) (Fin T) ℂ)
    (Uk : Matrix (Fin r) (Fin r) ℂ) (sk : Fin r → ℝ)
    (Vk : Matrix (Fin r) (Fin T) ℂ) :
    IsUserReducedSVD Hk Uk sk Vk =
      (Uk ∈ Matrix.unitaryGroup (Fin r) ℂ ∧
        (∀ i, 0 ≤ sk i) ∧
        Antitone sk ∧
        Vk * Vkᴴ = 1 ∧
        Hk = Ukᴴ * Matrix.diagonal (fun i ↦ (sk i : ℂ)) * Vk) := rfl

/-- Characterization of `IsUserReducedSVD` as a conjunction of its five defining conditions. -/
@[simp]
theorem isUserReducedSVD_iff {r T : ℕ} (Hk : Matrix (Fin r) (Fin T) ℂ)
    (Uk : Matrix (Fin r) (Fin r) ℂ) (sk : Fin r → ℝ)
    (Vk : Matrix (Fin r) (Fin T) ℂ) :
    IsUserReducedSVD Hk Uk sk Vk ↔
      Uk ∈ Matrix.unitaryGroup (Fin r) ℂ ∧
        (∀ i, 0 ≤ sk i) ∧
        Antitone sk ∧
        Vk * Vkᴴ = 1 ∧
        Hk = Ukᴴ * Matrix.diagonal (fun i ↦ (sk i : ℂ)) * Vk := Iff.rfl

/-- For any unitary matrix `U`, `Uᴴ * U = 1`. -/
theorem conjTranspose_mul_self_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ * U = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)

/-- For any unitary matrix `U`, `U * Uᴴ = 1`. -/
theorem mul_conjTranspose_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U * Uᴴ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)

/-- Every row `i` of the right singular factor `Vk` in `IsUserReducedSVD` has unit Euclidean
norm squared: `∑ t : Fin T, Complex.normSq (Vk i t) = 1`. -/
theorem IsUserReducedSVD.row_normSq_eq_one {r T : ℕ}
    {Hk : Matrix (Fin r) (Fin T) ℂ} {Uk : Matrix (Fin r) (Fin r) ℂ}
    {sk : Fin r → ℝ} {Vk : Matrix (Fin r) (Fin T) ℂ}
    (hSVD : IsUserReducedSVD Hk Uk sk Vk) (i : Fin r) :
    ∑ t : Fin T, Complex.normSq (Vk i t) = 1 := by
  have hrow : (Vk * Vkᴴ) i i = (1 : Matrix (Fin r) (Fin r) ℂ) i i := by
    rw [(isUserReducedSVD_iff Hk Uk sk Vk).mp hSVD |>.2.2.2.1]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    RCLike.star_def, Complex.mul_conj] at hrow
  exact Complex.ofReal_injective (by simpa using hrow)

/-- Every `r × T` complex channel matrix with `r ≤ T` admits a reduced Singular Value
Decomposition `IsUserReducedSVD Hk Uk sk Vk`. -/
theorem exists_isUserReducedSVD {r T : ℕ} (hrT : r ≤ T) (Hk : Matrix (Fin r) (Fin T) ℂ) :
    ∃ Uk sk Vk, IsUserReducedSVD Hk Uk sk Vk := by
  let e := EuclideanSpace.basisFun (Fin T) ℂ
  let f := EuclideanSpace.basisFun (Fin r) ℂ
  let A := Hk.toEuclideanLin
  obtain ⟨Ueq, Veq, hA⟩ :=
    LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_comp A e f
  let sk : Fin r → ℝ := fun i ↦ A.singularValues i
  let U₀ : Matrix (Fin r) (Fin r) ℂ := LinearMap.toMatrix f.toBasis f.toBasis Ueq.toLinearMap
  let V₀ : Matrix (Fin T) (Fin T) ℂ := LinearMap.toMatrix e.toBasis e.toBasis Veq.toLinearMap
  let P : Matrix (Fin r) (Fin T) ℂ :=
    Matrix.of fun (j : Fin r) (i : Fin T) ↦ if (j : ℕ) = i then 1 else 0
  let Uk : Matrix (Fin r) (Fin r) ℂ := U₀ᴴ
  let Vk : Matrix (Fin r) (Fin T) ℂ := P * V₀
  have hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin r) ℂ :=
    Ueq.toMatrix_mem_unitaryGroup f f
  have hV₀ : V₀ ∈ Matrix.unitaryGroup (Fin T) ℂ :=
    Veq.toMatrix_mem_unitaryGroup e e
  have hUk : Uk ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact conjTranspose_mul_self_eq_one hU₀
  have hP : P * Pᴴ = 1 := by
    ext j₁ j₂
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    have hj₁ : (j₁ : ℕ) < T := lt_of_lt_of_le j₁.isLt hrT
    rw [Finset.sum_eq_single ⟨j₁, hj₁⟩
      (fun i _ hi ↦ by
        have hne : (j₁ : ℕ) ≠ i := fun h ↦ hi (Fin.ext h.symm)
        simp [hne])
      (by simp)]
    by_cases h : j₁ = j₂
    · subst h
      simp
    · have hne : (j₂ : ℕ) ≠ (j₁ : ℕ) := Fin.val_ne_of_ne (Ne.symm h)
      simp [h, hne]
  have hVk : Vk * Vkᴴ = 1 := by
    calc Vk * Vkᴴ = (P * V₀) * (P * V₀)ᴴ := rfl
      _ = P * (V₀ * V₀ᴴ) * Pᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = P * (1 : Matrix (Fin T) (Fin T) ℂ) * Pᴴ := by
        rw [mul_conjTranspose_eq_one hV₀]
      _ = 1 := by rw [Matrix.mul_one, hP]
  have hHk : Hk = Ukᴴ * Matrix.diagonal (fun i ↦ (sk i : ℂ)) * Vk := by
    have hMat := congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hA
    rw [LinearMap.toMatrix_comp _ f.toBasis, LinearMap.toMatrix_comp _ e.toBasis,
      LinearMap.toMatrix_toLin] at hMat
    have hLHS : LinearMap.toMatrix e.toBasis f.toBasis A = Hk := by
      rw [show A = Hk.toEuclideanLin from rfl, Matrix.toEuclideanLin_eq_toLin_orthonormal,
        LinearMap.toMatrix_toLin]
    rw [hLHS] at hMat
    calc Hk = U₀ * ((Matrix.of fun (j : Fin r) (i : Fin T) ↦
          if (j : ℕ) = i then (A.singularValues i : ℂ) else 0) * V₀) :=
          hMat
      _ = U₀ * ((Matrix.diagonal (fun j ↦ (sk j : ℂ)) * P) * V₀) := by
          congr 2
          ext j i
          simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, P, sk]
          split_ifs with h
          · simp [h]
          · simp
      _ = Ukᴴ * Matrix.diagonal (fun i ↦ (sk i : ℂ)) * Vk := by
          simp only [Uk, Vk, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  exact ⟨Uk, sk, Vk, (isUserReducedSVD_iff Hk Uk sk Vk).mpr
    ⟨hUk, fun i ↦ A.singularValues_nonneg i,
      fun i j hij ↦ A.singularValues_antitone hij, hVk, hHk⟩⟩

end ReducedSVD

/-! ### Global channel decomposition and inter-layer correlation -/

section MainDecomposition

/-- Block-diagonal global left singular matrix `U = bdiag(U₁, ..., U_K)`. -/
def globalLeftUnitary {K : ℕ} {R : Fin K → ℕ}
    (U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ) :
    Matrix (Σ k : Fin K, Fin (R k)) (Σ k : Fin K, Fin (R k)) ℂ :=
  Matrix.blockDiagonal' U

/-- Definitional equality for `globalLeftUnitary`. -/
theorem globalLeftUnitary_def {K : ℕ} {R : Fin K → ℕ}
    (U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ) :
    globalLeftUnitary U = Matrix.blockDiagonal' U := rfl

/-- Intra-user block entry of `globalLeftUnitary`. -/
@[simp, grind =]
theorem globalLeftUnitary_apply_eq {K : ℕ} {R : Fin K → ℕ}
    (U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ)
    (k : Fin K) (r₁ r₂ : Fin (R k)) :
    globalLeftUnitary U ⟨k, r₁⟩ ⟨k, r₂⟩ = U k r₁ r₂ :=
  Matrix.blockDiagonal'_apply_eq U k r₁ r₂

/-- Off-diagonal user block entry of `globalLeftUnitary` vanishes. -/
@[simp, grind =]
theorem globalLeftUnitary_apply_ne {K : ℕ} {R : Fin K → ℕ}
    (U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ)
    {k₁ k₂ : Fin K} (r₁ : Fin (R k₁)) (r₂ : Fin (R k₂)) (hk : k₁ ≠ k₂) :
    globalLeftUnitary U ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne U r₁ r₂ hk

/-- Conjugate transpose of `globalLeftUnitary` is block-diagonal with blocks `(U k)ᴴ`. -/
@[simp]
theorem conjTranspose_globalLeftUnitary {K : ℕ} {R : Fin K → ℕ}
    (U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ) :
    (globalLeftUnitary U)ᴴ = globalLeftUnitary fun k ↦ (U k)ᴴ :=
  Matrix.blockDiagonal'_conjTranspose U

/-- Global diagonal singular-value matrix `S = diag(s₁,₁, ..., s_{K, R_K})`. -/
def globalSingMatrix {K : ℕ} {R : Fin K → ℕ} (s : ∀ k : Fin K, Fin (R k) → ℝ) :
    Matrix (Σ k : Fin K, Fin (R k)) (Σ k : Fin K, Fin (R k)) ℂ :=
  Matrix.diagonal fun kr ↦ (s kr.1 kr.2 : ℂ)

/-- Definitional equality for `globalSingMatrix`. -/
theorem globalSingMatrix_def {K : ℕ} {R : Fin K → ℕ} (s : ∀ k : Fin K, Fin (R k) → ℝ) :
    globalSingMatrix s = Matrix.diagonal fun kr ↦ (s kr.1 kr.2 : ℂ) := rfl

/-- Entrywise evaluation of `globalSingMatrix`. -/
@[simp, grind =]
theorem globalSingMatrix_apply {K : ℕ} {R : Fin K → ℕ} (s : ∀ k : Fin K, Fin (R k) → ℝ)
    (kr₁ kr₂ : Σ k : Fin K, Fin (R k)) :
    globalSingMatrix s kr₁ kr₂ = if kr₁ = kr₂ then (s kr₁.1 kr₁.2 : ℂ) else 0 :=
  Matrix.diagonal_apply _ kr₁ kr₂

/-- Inter-layer correlation matrix `C = V * Vᴴ - I`. -/
def interLayerCorr {ιR : Type*} [DecidableEq ιR] {T : ℕ}
    (V : Matrix ιR (Fin T) ℂ) : Matrix ιR ιR ℂ :=
  V * Vᴴ - 1

/-- Definitional equality for `interLayerCorr`. -/
theorem interLayerCorr_def {ιR : Type*} [DecidableEq ιR] {T : ℕ}
    (V : Matrix ιR (Fin T) ℂ) :
    interLayerCorr V = V * Vᴴ - 1 := rfl

/-- Entrywise evaluation of `interLayerCorr`. -/
@[simp, grind =]
theorem interLayerCorr_apply {ιR : Type*} [DecidableEq ιR] {T : ℕ}
    (V : Matrix ιR (Fin T) ℂ) (i j : ιR) :
    interLayerCorr V i j = (V * Vᴴ) i j - (1 : Matrix ιR ιR ℂ) i j := rfl

/-- Block-diagonal concatenation of per-user unitary matrices is globally unitary. -/
theorem globalLeftUnitary_mem_unitaryGroup {K : ℕ} {R : Fin K → ℕ}
    {U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin (R k)) ℂ) :
    globalLeftUnitary U ∈ Matrix.unitaryGroup (Σ k : Fin K, Fin (R k)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, globalLeftUnitary_def,
    Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
  have hmul : (fun k ↦ U k * (U k)ᴴ) =
      (1 : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ) :=
    funext fun k ↦ mul_conjTranspose_eq_one (hU k)
  rw [hmul, Matrix.blockDiagonal'_one]

/-- The global singular-value matrix equals the block-diagonal concatenation of per-user diagonal
singular-value matrices. -/
theorem globalSingMatrix_eq_blockDiagonal' {K : ℕ} {R : Fin K → ℕ}
    (s : ∀ k : Fin K, Fin (R k) → ℝ) :
    globalSingMatrix s =
      Matrix.blockDiagonal' (fun k ↦ Matrix.diagonal fun r ↦ (s k r : ℂ)) :=
  (Matrix.blockDiagonal'_diagonal fun k r ↦ (s k r : ℂ)).symm

/-- The inter-layer correlation matrix `C = V * Vᴴ - 1` is Hermitian. -/
theorem interLayerCorr_isHermitian {ιR : Type*} [DecidableEq ιR] {T : ℕ}
    (V : Matrix ιR (Fin T) ℂ) :
    (interLayerCorr V).IsHermitian := by
  rw [Matrix.IsHermitian, interLayerCorr_def, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]

/-- **Main Channel Decomposition**: given per-user reduced SVDs
`H_k = U_kᴴ S_k V_k`, the global channel decomposes as `H = Uᴴ S V` with `U` block-diagonal
unitary and `S` diagonal; moreover `C = V Vᴴ - I` is Hermitian, has zero diagonal and zero
intra-user blocks, and equals `V_{k₁} V_{k₂}ᴴ` on off-diagonal blocks `k₁ ≠ k₂`. -/
theorem mainChannelDecomposition {K T : ℕ} {R : Fin K → ℕ}
    {H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k : Fin K, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k : Fin K, Fin (R k) → ℝ}
    {V : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ}
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k)) :
    rowStackChannel H = (globalLeftUnitary U)ᴴ * globalSingMatrix s * rowStackChannel V ∧
      globalLeftUnitary U ∈ Matrix.unitaryGroup (Σ k : Fin K, Fin (R k)) ℂ ∧
      globalSingMatrix s =
        Matrix.blockDiagonal' (fun k ↦ Matrix.diagonal fun r ↦ (s k r : ℂ)) ∧
      (interLayerCorr (rowStackChannel V)).IsHermitian ∧
      (∀ kr : Σ k : Fin K, Fin (R k), interLayerCorr (rowStackChannel V) kr kr = 0) ∧
      (∀ (k : Fin K) (r₁ r₂ : Fin (R k)),
        interLayerCorr (rowStackChannel V) ⟨k, r₁⟩ ⟨k, r₂⟩ = 0) ∧
      (∀ (k₁ k₂ : Fin K) (r₁ : Fin (R k₁)) (r₂ : Fin (R k₂)), k₁ ≠ k₂ →
        interLayerCorr (rowStackChannel V) ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ = (V k₁ * (V k₂)ᴴ) r₁ r₂) := by
  have hFact : rowStackChannel H =
      (globalLeftUnitary U)ᴴ * globalSingMatrix s * rowStackChannel V := by
    rw [conjTranspose_globalLeftUnitary, globalLeftUnitary_def, globalSingMatrix_eq_blockDiagonal',
      ← Matrix.blockDiagonal'_mul]
    ext ⟨k, r⟩ t
    simp only [rowStackChannel_apply, Matrix.mul_apply, Fintype.sum_sigma]
    rw [Fintype.sum_eq_single k (fun k' hk' ↦ Finset.sum_eq_zero fun r' _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk'.symm, zero_mul])]
    simp only [Matrix.blockDiagonal'_apply_eq]
    have hHk := (isUserReducedSVD_iff (H k) (U k) (s k) (V k)).mp (hSVD k) |>.2.2.2.2
    rw [hHk, Matrix.mul_apply]
  have hIntra : ∀ (k : Fin K) (r₁ r₂ : Fin (R k)),
      interLayerCorr (rowStackChannel V) ⟨k, r₁⟩ ⟨k, r₂⟩ = 0 := by
    intro k r₁ r₂
    have hVk := (isUserReducedSVD_iff (H k) (U k) (s k) (V k)).mp (hSVD k) |>.2.2.2.1
    rw [interLayerCorr_apply, Matrix.mul_apply]
    simp only [rowStackChannel_apply, conjTranspose_rowStackChannel, colStackPrecoder_apply,
      Matrix.one_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    rw [← Matrix.mul_apply, hVk, Matrix.one_apply, sub_self]
  have hDiag : ∀ kr : Σ k : Fin K, Fin (R k), interLayerCorr (rowStackChannel V) kr kr = 0 :=
    fun ⟨k, r⟩ ↦ hIntra k r r
  have hInter : ∀ (k₁ k₂ : Fin K) (r₁ : Fin (R k₁)) (r₂ : Fin (R k₂)), k₁ ≠ k₂ →
      interLayerCorr (rowStackChannel V) ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ = (V k₁ * (V k₂)ᴴ) r₁ r₂ := by
    intro k₁ k₂ r₁ r₂ hk
    simp [interLayerCorr_apply, Matrix.mul_apply, hk]
  exact ⟨hFact,
    globalLeftUnitary_mem_unitaryGroup fun k ↦ (isUserReducedSVD_iff _ _ _ _).mp (hSVD k) |>.1,
    globalSingMatrix_eq_blockDiagonal' s,
    interLayerCorr_isHermitian (rowStackChannel V),
    hDiag, hIntra, hInter⟩

end MainDecomposition

/-! ### Optimization convergence tolerances -/

section OptimizationTolerances

/-- Convergence tolerances `(ε_g, ε_c)` for Algorithm 1. -/
@[ext]
structure OptTolerances where
  /-- Termination tolerance `ε_g` on the gradient norm (`OptimalityTolerance`). -/
  gradTol : ℝ
  /-- Termination tolerance `ε_c` on objective and parameter changes (`StepTolerance`). -/
  changeTol : ℝ
  /-- Strict positivity of `gradTol`. -/
  gradTol_pos : 0 < gradTol
  /-- Strict positivity of `changeTol`. -/
  changeTol_pos : 0 < changeTol

end OptimizationTolerances

/-! ### Concrete non-degenerate intended-domain witness -/

section Witness

/-- Receive antenna counts `R = ![2, 2]` for the 2-user, 4-transmit-antenna witness. -/
@[reducible]
def witnessR : Fin 2 → ℕ := fun _ ↦ 2

/-- Definitional equality for `witnessR` as `![2, 2]`. -/
theorem witnessR_def : witnessR = ![2, 2] := by
  ext k
  fin_cases k <;> rfl

/-- Evaluation of `witnessR` at user `k`. -/
@[simp]
theorem witnessR_apply (k : Fin 2) : witnessR k = 2 := rfl

/-- Stream counts `L = ![1, 1]` for the 2-user, 4-transmit-antenna witness. -/
@[reducible]
def witnessL : Fin 2 → ℕ := fun _ ↦ 1

/-- Definitional equality for `witnessL` as `![1, 1]`. -/
theorem witnessL_def : witnessL = ![1, 1] := by
  ext k
  fin_cases k <;> rfl

/-- Evaluation of `witnessL` at user `k`. -/
@[simp]
theorem witnessL_apply (k : Fin 2) : witnessL k = 1 := rfl

/-- Per-user singular values for the 2-user witness: `![2, 1]` for user `0` and `![1, 1 / 2]` for
user `1`. -/
noncomputable def witnessSing (k : Fin 2) : Fin (witnessR k) → ℝ :=
  if k = 0 then ![2, 1] else ![1, 1 / 2]

/-- Definitional equality for `witnessSing`. -/
theorem witnessSing_def (k : Fin 2) :
    witnessSing k = if k = 0 then ![2, 1] else ![1, 1 / 2] := rfl

/-- Evaluation of `witnessSing` at user `k` and receive antenna `r`. -/
@[simp, grind =]
theorem witnessSing_apply (k : Fin 2) (r : Fin (witnessR k)) :
    witnessSing k r = (if k = 0 then ![2, 1] else ![1, 1 / 2]) r := rfl

/-- Per-user left unitary factors `U_k` for the 2-user witness. -/
def witnessU (k : Fin 2) : Matrix (Fin (witnessR k)) (Fin (witnessR k)) ℂ :=
  Matrix.of fun r₁ r₂ ↦
    if k = 0 then (if r₁ = r₂ then 1 else 0)
    else (if r₁ = r₂ then 0 else 1)

/-- Definitional equality for `witnessU`. -/
theorem witnessU_def (k : Fin 2) :
    witnessU k = Matrix.of fun r₁ r₂ ↦
      if k = 0 then (if r₁ = r₂ then 1 else 0)
      else (if r₁ = r₂ then 0 else 1) := rfl

/-- Entrywise evaluation of `witnessU`. -/
@[simp, grind =]
theorem witnessU_apply (k : Fin 2) (r₁ r₂ : Fin (witnessR k)) :
    witnessU k r₁ r₂ =
      if k = 0 then (if r₁ = r₂ then 1 else 0)
      else (if r₁ = r₂ then 0 else 1) := rfl

/-- Per-user right singular row-orthonormal factors `V_k` for the 2-user, 4-antenna witness:
rows `(1, 0, 0, 0), (0, 1, 0, 0)` for user `0` and `(3/5, 0, 4/5, 0), (0, 0, 0, 1)` for
user `1`. -/
noncomputable def witnessV (k : Fin 2) : Matrix (Fin (witnessR k)) (Fin 4) ℂ :=
  Matrix.of fun r t ↦
    if k = 0 then
      (if r = 0 then ![1, 0, 0, 0] t else ![0, 1, 0, 0] t)
    else
      (if r = 0 then ![3 / 5, 0, 4 / 5, 0] t else ![0, 0, 0, 1] t)

/-- Definitional equality for `witnessV`. -/
theorem witnessV_def (k : Fin 2) :
    witnessV k = Matrix.of fun r t ↦
      if k = 0 then
        (if r = 0 then ![1, 0, 0, 0] t else ![0, 1, 0, 0] t)
      else
        (if r = 0 then ![3 / 5, 0, 4 / 5, 0] t else ![0, 0, 0, 1] t) := rfl

/-- Entrywise evaluation of `witnessV`. -/
@[simp, grind =]
theorem witnessV_apply (k : Fin 2) (r : Fin (witnessR k)) (t : Fin 4) :
    witnessV k r t =
      if k = 0 then
        (if r = 0 then ![1, 0, 0, 0] t else ![0, 1, 0, 0] t)
      else
        (if r = 0 then ![3 / 5, 0, 4 / 5, 0] t else ![0, 0, 0, 1] t) := rfl

/-- Per-user channel matrices `H_k = U_kᴴ S_k V_k` for the 2-user witness. -/
noncomputable def witnessH (k : Fin 2) : Matrix (Fin (witnessR k)) (Fin 4) ℂ :=
  (witnessU k)ᴴ * Matrix.diagonal (fun r ↦ (witnessSing k r : ℂ)) * witnessV k

/-- Definitional equality for `witnessH`. -/
theorem witnessH_def (k : Fin 2) :
    witnessH k =
      (witnessU k)ᴴ * Matrix.diagonal (fun r ↦ (witnessSing k r : ℂ)) * witnessV k := rfl

/-- Entrywise evaluation of `witnessH`. -/
@[simp, grind =]
theorem witnessH_apply (k : Fin 2) (r : Fin (witnessR k)) (t : Fin 4) :
    witnessH k r t =
      ((witnessU k)ᴴ * Matrix.diagonal (fun i ↦ (witnessSing k i : ℂ)) * witnessV k) r t := rfl

/-- Both users in the concrete witness satisfy `IsUserReducedSVD`. -/
theorem witness_isUserReducedSVD :
    ∀ k : Fin 2, IsUserReducedSVD (witnessH k) (witnessU k) (witnessSing k) (witnessV k) := by
  intro k
  rw [isUserReducedSVD_iff]
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · fin_cases k <;>
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  · intro r
    fin_cases k <;> fin_cases r <;> simp
  · intro r₁ r₂ hr
    fin_cases k
    · fin_cases r₁ <;> fin_cases r₂ <;> simp_all
    · fin_cases r₁ <;> fin_cases r₂ <;> simp_all
      norm_num
  · fin_cases k
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, map_ofNat]
      norm_num

/-- Main channel decomposition instantiated on the concrete 2-user witness. -/
theorem witness_mainChannelDecomposition :
    rowStackChannel witnessH =
        (globalLeftUnitary witnessU)ᴴ * globalSingMatrix witnessSing * rowStackChannel witnessV ∧
      globalLeftUnitary witnessU ∈ Matrix.unitaryGroup (Σ k : Fin 2, Fin (witnessR k)) ℂ ∧
      globalSingMatrix witnessSing =
        Matrix.blockDiagonal' (fun k ↦ Matrix.diagonal fun r ↦ (witnessSing k r : ℂ)) ∧
      (interLayerCorr (rowStackChannel witnessV)).IsHermitian ∧
      (∀ kr : Σ k : Fin 2, Fin (witnessR k),
        interLayerCorr (rowStackChannel witnessV) kr kr = 0) ∧
      (∀ (k : Fin 2) (r₁ r₂ : Fin (witnessR k)),
        interLayerCorr (rowStackChannel witnessV) ⟨k, r₁⟩ ⟨k, r₂⟩ = 0) ∧
      (∀ (k₁ k₂ : Fin 2) (r₁ : Fin (witnessR k₁)) (r₂ : Fin (witnessR k₂)), k₁ ≠ k₂ →
        interLayerCorr (rowStackChannel witnessV) ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ =
          (witnessV k₁ * (witnessV k₂)ᴴ) r₁ r₂) :=
  mainChannelDecomposition witness_isUserReducedSVD

/-- The concrete witness is non-degenerate: its inter-layer correlation matrix `C = V * Vᴴ - 1`
is nonzero because user `0` and user `1` have non-orthogonal right singular vectors. -/
theorem witness_interLayerCorr_ne_zero :
    interLayerCorr (rowStackChannel witnessV) ≠ 0 := by
  intro hzero
  have hEntry : interLayerCorr (rowStackChannel witnessV) ⟨0, 0⟩ ⟨1, 0⟩ = 0 := by
    rw [hzero]
    rfl
  have hInter := witness_mainChannelDecomposition.2.2.2.2.2.2 0 1 0 0 (by decide)
  rw [hInter] at hEntry
  simp [Matrix.mul_apply, Fin.sum_univ_four] at hEntry

end Witness

end Papers.arxiv_2107_00853

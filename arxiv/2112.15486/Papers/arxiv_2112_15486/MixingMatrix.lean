module

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Mixing Matrices, Spectral Ordering, and Consensus Contraction in Decentralized Federated Learning

This module formalizes the mixing matrix framework for decentralized federated learning (DFL) from
Yifan Hua, Kevin Miller, Andrea L. Bertozzi, Chen Qian, and Bao Wang,
*"Efficient and Reliable Overlay Networks for Decentralized Federated Learning"*
(`arXiv:2112.15486v1`, `CC0 1.0`, `main.tex`, Section 2 and
Appendix A):

1. **Consensus projection (`consensusProj`)**: the rank-one averaging matrix
   $P = \frac{1}{|V|} \mathbf{1}\mathbf{1}^\top$, its symmetry, idempotence, action on $\mathbf{1}$,
   and relation $I - P = \mathrm{centeringProj}(V)$.
2. **Mixing matrix predicate (`IsMixingMatrix`)**: graph sparsity and strict edge/diagonal
   positivity, symmetry, null-space characterization $\ker(I - M) = \mathrm{span}\{\mathbf{1}\}$,
   and spectral enclosure $I \succeq M \succ -I$, together with entrywise nonnegativity,
   double stochasticity (`doublyStochastic ℝ V`), and graph connectivity.
3. **Sorted eigenvalues & spectral ordering (`mixingEigenvalues`)**: nonincreasing eigenvalues
   $1 = \lambda_1(M) > \lambda_2(M) \ge \dots \ge \lambda_N(M) > -1$ on nontrivial vertex sets.
4. **Mixing rate (`mixingRate`)**: $\lambda(M) = \max\{|\lambda_2(M)|, |\lambda_N(M)|\} \in [0, 1)$
   (defaulting to $0$ when $|V| \le 1$) and uniform bound $|\lambda_i(M)| \le \lambda(M)$ for
   $i \ge 2$.
5. **Commutation & contraction bounds**: $M P = P M = P$, $M^j - P = (M - P)^j$ for $j \ge 1$,
   spectral operator-norm contraction $\|M^j - P\|_2 \le \lambda(M)^j$ for all $j \in \mathbb{N}$,
   coordinate-free Hilbert-space Frobenius contraction on any real inner product space $E$, and
   matrix Frobenius-norm contraction $\|A (M^j - P)\|_F \le \|A\|_F \lambda(M)^j$.
6. **Non-vacuity witness on $K_2$**: explicit symmetric mixing matrix $M_{\mathrm{witness}}$ on
   $\top : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ 2)$ with eigenvalues $1, 1/2$ and
   $\lambda(M_{\mathrm{witness}}) = 1/2$.

## Main declarations

- **Consensus projection**: `Papers.«arxiv-2112.15486».consensusProj`,
  `Papers.«arxiv-2112.15486».consensusProj_def`,
  `Papers.«arxiv-2112.15486».consensusProj_apply`, `Papers.«arxiv-2112.15486».isSymm_consensusProj`,
  `Papers.«arxiv-2112.15486».isHermitian_consensusProj`,
  `Papers.«arxiv-2112.15486».consensusProj_mulVec_apply`,
  `Papers.«arxiv-2112.15486».consensusProj_mul_consensusProj`,
  `Papers.«arxiv-2112.15486».consensusProj_mulVec_one`,
  `Papers.«arxiv-2112.15486».one_sub_consensusProj_eq_centeringProj`.
- **Mixing matrix & properties**: `Papers.«arxiv-2112.15486».IsMixingMatrix`,
  `Papers.«arxiv-2112.15486».isMixingMatrix_def`, `Papers.«arxiv-2112.15486».isMixingMatrix_iff`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.support_zero`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.pos_of_eq_or_adj`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.pos_diag`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.pos_of_adj`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.isSymm`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.isHermitian`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.ker_one_sub_iff`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.posSemidef_one_sub`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.posDef_add_one`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.mulVec_one`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.vecMul_one`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.nonneg`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.doublyStochastic`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.preconnected`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.connected`.
- **Sorted spectrum & mixing rate**: `Papers.«arxiv-2112.15486».mixingEigenvalues`,
  `Papers.«arxiv-2112.15486».mixingEigenvalues_def`,
  `Papers.«arxiv-2112.15486».mixingEigenvalues_apply`,
  `Papers.«arxiv-2112.15486».isHermitian_posSemidef_one_sub_iff`,
  `Papers.«arxiv-2112.15486».isHermitian_posDef_add_one_iff`,
  `Papers.«arxiv-2112.15486».mixingEigenvalues_eq_of_orthonormalBasis`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.antitone_mixingEigenvalues`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.mixingEigenvalues_le_one`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.neg_one_lt_mixingEigenvalues`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.mixingEigenvalues_zero_eq_one`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.mixingEigenvalues_mem_Ioo`,
  `Papers.«arxiv-2112.15486».mixingRate`, `Papers.«arxiv-2112.15486».mixingRate_def`,
  `Papers.«arxiv-2112.15486».mixingRate_nonneg`,
  `Papers.«arxiv-2112.15486».mixingRate_le_of_forall_abs_le`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.mixingRate_lt_one`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.abs_mixingEigenvalues_le_mixingRate`.
- **Commutation & contraction**: `Papers.«arxiv-2112.15486».IsMixingMatrix.mul_consensusProj`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.consensusProj_mul`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.pow_mul_consensusProj`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.consensusProj_mul_pow`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.one_sub_consensusProj_mul_pow`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.pow_mul_one_sub_consensusProj`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.isSymm_pow_sub_consensusProj`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.pow_sub_consensusProj_eq`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.l2_opNorm_pow_sub_consensusProj_le`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.sqrt_sum_norm_sq_mulVec_pow_sub_proj_le`,
  `Papers.«arxiv-2112.15486».IsMixingMatrix.frobenius_norm_mul_pow_sub_proj_le`.
- **Non-vacuity witness**: `Papers.«arxiv-2112.15486».witnessMixingMatrix`,
  `Papers.«arxiv-2112.15486».witnessMixingMatrix_def`,
  `Papers.«arxiv-2112.15486».witnessMixingMatrix_apply`,
  `Papers.«arxiv-2112.15486».mixingEigenvalues_witnessMixingMatrix`,
  `Papers.«arxiv-2112.15486».isMixingMatrix_witness_fin_two`,
  `Papers.«arxiv-2112.15486».mixingRate_witness_fin_two`.

## Source correspondence

- `main.tex`, Section 2 (`\label{def:mixing-matrix}`, lines 200–221):
  `IsMixingMatrix`, `mixingEigenvalues`, `IsMixingMatrix.antitone_mixingEigenvalues`,
  `IsMixingMatrix.mixingEigenvalues_zero_eq_one`, `IsMixingMatrix.mixingEigenvalues_mem_Ioo`,
  `mixingRate`, `IsMixingMatrix.mixingRate_lt_one`,
  `IsMixingMatrix.abs_mixingEigenvalues_le_mixingRate`.
- `main.tex`, Appendix A (proof of `\label{lemma:for-stability}`,
  lines 940–945): `consensusProj`, `IsMixingMatrix.mul_consensusProj`,
  `IsMixingMatrix.consensusProj_mul`, `IsMixingMatrix.pow_sub_consensusProj_eq`,
  `IsMixingMatrix.l2_opNorm_pow_sub_consensusProj_le`,
  `IsMixingMatrix.sqrt_sum_norm_sq_mulVec_pow_sub_proj_le`,
  `IsMixingMatrix.frobenius_norm_mul_pow_sub_proj_le`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2112_15486

/-! ### 1. Consensus Projection Matrix -/

section ConsensusProj

variable (V : Type*) [Fintype V]

/-- The rank-one consensus averaging projection matrix $P = \frac{1}{|V|} \mathbf{1}\mathbf{1}^\top$
with every entry equal to $|V|^{-1}$. -/
noncomputable def consensusProj : Matrix V V ℝ :=
  Matrix.of fun _ _ ↦ (Fintype.card V : ℝ)⁻¹

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».consensusProj`. -/
lemma consensusProj_def :
    consensusProj V = Matrix.of fun _ _ ↦ (Fintype.card V : ℝ)⁻¹ := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2112.15486».consensusProj`. -/
@[simp, grind =]
lemma consensusProj_apply (u v : V) :
    consensusProj V u v = (Fintype.card V : ℝ)⁻¹ := rfl

/-- The consensus projection matrix `Papers.«arxiv-2112.15486».consensusProj V` is symmetric. -/
theorem isSymm_consensusProj : (consensusProj V).IsSymm := by
  ext u v; rfl

/-- The consensus projection matrix `Papers.«arxiv-2112.15486».consensusProj V` is Hermitian. -/
theorem isHermitian_consensusProj : (consensusProj V).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_consensusProj V)

/-- Coordinatewise action of `Papers.«arxiv-2112.15486».consensusProj V`: replaces every entry with
the
uniform average across `V`. -/
theorem consensusProj_mulVec_apply (x : V → ℝ) (u : V) :
    (consensusProj V *ᵥ x) u = (Fintype.card V : ℝ)⁻¹ * ∑ v : V, x v := by
  simp only [Matrix.mulVec, dotProduct, consensusProj_apply, Finset.mul_sum]

/-- The consensus projection matrix is idempotent on any nonempty finite vertex set: `P * P = P`. -/
theorem consensusProj_mul_consensusProj [Nonempty V] :
    consensusProj V * consensusProj V = consensusProj V := by
  ext u v
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.mul_apply]
  simp only [consensusProj_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hne]

/-- The consensus projection fixes the all-ones vector on any nonempty finite vertex set:
`P *ᵥ 1 = 1`. -/
theorem consensusProj_mulVec_one [Nonempty V] :
    consensusProj V *ᵥ (1 : V → ℝ) = 1 := by
  ext u
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [consensusProj_mulVec_apply]
  simp [hne]

/-- Subtracting `Papers.«arxiv-2112.15486».consensusProj V` from the identity yields
`Matrix.centeringProj V`:
`I - P = Matrix.centeringProj V`. -/
theorem one_sub_consensusProj_eq_centeringProj [DecidableEq V] :
    (1 : Matrix V V ℝ) - consensusProj V = Matrix.centeringProj V := by
  ext u v
  rw [Matrix.sub_apply, Matrix.one_apply, consensusProj_apply, Matrix.centeringProj_apply]

end ConsensusProj

/-! ### 2. Mixing Matrix Predicate and Basic Properties -/

section MixingMatrixDef

/-- A real matrix `M : Matrix V V ℝ` is a mixing matrix for a simple graph `G : SimpleGraph V` if:
1. `M i j = 0` whenever `i ≠ j` and `¬ G.Adj i j`, while `0 < M i j` whenever `i = j ∨ G.Adj i j`;
2. `M` is symmetric (`M.IsSymm`);
3. `ker (I - M) = span {1}`, i.e., `(1 - M) *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c`;
4. `I - M` is positive semidefinite and `M + I` is positive definite (`I ⪰ M ≻ -I`). -/
def IsMixingMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M : Matrix V V ℝ) : Prop :=
  (∀ i j : V, i ≠ j → ¬ G.Adj i j → M i j = 0) ∧
    (∀ i j : V, (i = j ∨ G.Adj i j) → 0 < M i j) ∧
    M.IsSymm ∧
    (∀ x : V → ℝ, (1 - M) *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c) ∧
    (1 - M).PosSemidef ∧
    (M + 1).PosDef

/-- Definitional equality for `Papers.«arxiv-2112.15486».IsMixingMatrix`. -/
lemma isMixingMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M : Matrix V V ℝ) :
    IsMixingMatrix G M =
      ((∀ i j : V, i ≠ j → ¬ G.Adj i j → M i j = 0) ∧
        (∀ i j : V, (i = j ∨ G.Adj i j) → 0 < M i j) ∧
        M.IsSymm ∧
        (∀ x : V → ℝ, (1 - M) *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c) ∧
        (1 - M).PosSemidef ∧
        (M + 1).PosDef) := rfl

/-- Characterization of `Papers.«arxiv-2112.15486».IsMixingMatrix`. -/
@[grind =]
theorem isMixingMatrix_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M : Matrix V V ℝ) :
    IsMixingMatrix G M ↔
      (∀ i j : V, i ≠ j → ¬ G.Adj i j → M i j = 0) ∧
        (∀ i j : V, (i = j ∨ G.Adj i j) → 0 < M i j) ∧
        M.IsSymm ∧
        (∀ x : V → ℝ, (1 - M) *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c) ∧
        (1 - M).PosSemidef ∧
        (M + 1).PosDef := Iff.rfl

section Accessors

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {M : Matrix V V ℝ}

/-- Off-diagonal entries of a mixing matrix vanish outside the edges of `G`. -/
theorem IsMixingMatrix.support_zero (hM : IsMixingMatrix G M) {i j : V} (hij : i ≠ j)
    (hadj : ¬ G.Adj i j) : M i j = 0 :=
  hM.1 i j hij hadj

/-- Diagonal and edge entries of a mixing matrix are strictly positive. -/
theorem IsMixingMatrix.pos_of_eq_or_adj (hM : IsMixingMatrix G M) {i j : V}
    (h : i = j ∨ G.Adj i j) : 0 < M i j :=
  hM.2.1 i j h

/-- Every diagonal entry of a mixing matrix is strictly positive. -/
theorem IsMixingMatrix.pos_diag (hM : IsMixingMatrix G M) (i : V) : 0 < M i i :=
  hM.pos_of_eq_or_adj (Or.inl rfl)

/-- Every edge-adjacent entry of a mixing matrix is strictly positive. -/
theorem IsMixingMatrix.pos_of_adj (hM : IsMixingMatrix G M) {i j : V} (h : G.Adj i j) :
    0 < M i j :=
  hM.pos_of_eq_or_adj (Or.inr h)

/-- A mixing matrix is symmetric. -/
theorem IsMixingMatrix.isSymm (hM : IsMixingMatrix G M) : M.IsSymm :=
  hM.2.2.1

/-- A mixing matrix is Hermitian. -/
theorem IsMixingMatrix.isHermitian (hM : IsMixingMatrix G M) : M.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr hM.isSymm

/-- The null space of `1 - M` consists precisely of constant vectors. -/
theorem IsMixingMatrix.ker_one_sub_iff (hM : IsMixingMatrix G M) (x : V → ℝ) :
    (1 - M) *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c :=
  hM.2.2.2.1 x

/-- For a mixing matrix `M`, `1 - M` is positive semidefinite. -/
theorem IsMixingMatrix.posSemidef_one_sub (hM : IsMixingMatrix G M) : (1 - M).PosSemidef :=
  hM.2.2.2.2.1

/-- For a mixing matrix `M`, `M + 1` is positive definite. -/
theorem IsMixingMatrix.posDef_add_one (hM : IsMixingMatrix G M) : (M + 1).PosDef :=
  hM.2.2.2.2.2

/-- Every mixing matrix fixes the all-ones column vector: `M *ᵥ 1 = 1`. -/
theorem IsMixingMatrix.mulVec_one (hM : IsMixingMatrix G M) : M *ᵥ (1 : V → ℝ) = 1 := by
  have hker : (1 - M) *ᵥ (1 : V → ℝ) = 0 :=
    (hM.ker_one_sub_iff (1 : V → ℝ)).mpr ⟨1, rfl⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
  exact hker.symm

/-- Every mixing matrix fixes the all-ones row vector: `1 ᵥ* M = 1`. -/
theorem IsMixingMatrix.vecMul_one (hM : IsMixingMatrix G M) : (1 : V → ℝ) ᵥ* M = 1 := by
  rw [← hM.isSymm.eq, Matrix.vecMul_transpose]
  exact hM.mulVec_one

/-- Every entry of a mixing matrix is nonnegative. -/
theorem IsMixingMatrix.nonneg (hM : IsMixingMatrix G M) (i j : V) : 0 ≤ M i j := by
  by_cases hij : i = j
  · subst hij; exact (hM.pos_diag i).le
  · by_cases hadj : G.Adj i j
    · exact (hM.pos_of_adj hadj).le
    · rw [hM.support_zero hij hadj]

/-- Every mixing matrix is doubly stochastic. -/
theorem IsMixingMatrix.doublyStochastic (hM : IsMixingMatrix G M) :
    M ∈ doublyStochastic ℝ V :=
  mem_doublyStochastic.mpr ⟨hM.nonneg, hM.mulVec_one, hM.vecMul_one⟩

/-- Any graph admitting a mixing matrix is preconnected. -/
theorem IsMixingMatrix.preconnected (hM : IsMixingMatrix G M) : G.Preconnected := by
  classical
  intro u v
  let x : V → ℝ := fun w ↦ if G.Reachable u w then 1 else 0
  have hx : (1 - M) *ᵥ x = 0 := by
    ext w
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply]
    have hrow : ∑ z : V, M w z = 1 := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun hM.mulVec_one w
    have hdiff : x w - (M *ᵥ x) w = ∑ z : V, M w z * (x w - x z) := by
      calc x w - (M *ᵥ x) w
          = (∑ z : V, M w z) * x w - ∑ z : V, M w z * x z := by rw [hrow, one_mul]; rfl
        _ = ∑ z : V, (M w z * x w - M w z * x z) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        _ = ∑ z : V, M w z * (x w - x z) :=
            Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hdiff]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hwz : w = z
    · subst hwz; simp
    · by_cases hadj : G.Adj w z
      · have hreach : G.Reachable u w ↔ G.Reachable u z :=
          ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
        simp [x, hreach]
      · rw [hM.support_zero hwz hadj, zero_mul]
  obtain ⟨c, hc⟩ := (hM.ker_one_sub_iff x).mp hx
  have hcu : x u = c := congr_fun hc u
  have hcv : x v = c := congr_fun hc v
  have hu1 : x u = 1 := by simp [x]
  have hv1 : x v = 1 := by rw [hcv, ← hcu, hu1]
  by_contra hnot
  have hv0 : x v = 0 := by simp [x, hnot]
  linarith

/-- Any graph on a nonempty vertex set admitting a mixing matrix is connected. -/
theorem IsMixingMatrix.connected [Nonempty V] (hM : IsMixingMatrix G M) : G.Connected :=
  ⟨hM.preconnected⟩

end Accessors

end MixingMatrixDef

/-! ### 3. Sorted Eigenvalues and Spectral Ordering -/

section SortedEigenvalues

/-- The real eigenvalues of a matrix `M : Matrix V V ℝ` sorted in nonincreasing order
$\lambda_1(M) \ge \lambda_2(M) \ge \dots \ge \lambda_N(M)$ when `M` is Hermitian, and `0`
otherwise. -/
noncomputable def mixingEigenvalues {V : Type*} [Fintype V] (M : Matrix V V ℝ) :
    Fin (Fintype.card V) → ℝ :=
  let _ := Classical.decEq V
  if h : M.IsHermitian then h.eigenvalues₀ else 0

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».mixingEigenvalues`. -/
lemma mixingEigenvalues_def {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    mixingEigenvalues M = if h : M.IsHermitian then h.eigenvalues₀ else 0 := by
  unfold mixingEigenvalues; congr!

/-- Pointwise evaluation of `Papers.«arxiv-2112.15486».mixingEigenvalues` on a Hermitian matrix. -/
@[grind =]
lemma mixingEigenvalues_apply {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.IsHermitian) (i : Fin (Fintype.card V)) :
    mixingEigenvalues M i = hM.eigenvalues₀ i := by
  rw [mixingEigenvalues_def, dite_eq_left hM]

open scoped ComplexOrder in
/-- For a Hermitian matrix `M`, `1 - M` is positive semidefinite if and only if every sorted
eigenvalue of `M` is at most `1`. -/
theorem isHermitian_posSemidef_one_sub_iff {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    (1 - M).PosSemidef ↔ ∀ i : Fin (Fintype.card V), mixingEigenvalues M i ≤ 1 := by
  have hu : IsUnit (hM.eigenvectorUnitary : Matrix V V ℝ) :=
    ⟨⟨hM.eigenvectorUnitary, star hM.eigenvectorUnitary,
      Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩, rfl⟩
  have h1 : (1 - (1 : ℝ) • M).PosSemidef ↔ ∀ j : V, 0 ≤ 1 - hM.eigenvalues j := by
    rw [hM.one_sub_smul_eq_conjStarAlgAut_diagonal 1, Unitary.conjStarAlgAut_apply,
      Matrix.IsUnit.posSemidef_star_right_conjugate_iff hu, Matrix.posSemidef_diagonal_iff]
    simp
  rw [one_smul] at h1
  rw [h1]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine ⟨fun h i ↦ ?_, fun h j ↦ ?_⟩
  · have hi := h (e i)
    rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply, ← mixingEigenvalues_apply hM] at hi
    linarith
  · have hj := h (e.symm j)
    rw [mixingEigenvalues_apply hM] at hj
    change 0 ≤ 1 - hM.eigenvalues₀ (e.symm j)
    linarith

/-- For a Hermitian matrix `M`, `M + 1` is positive definite if and only if every sorted
eigenvalue of `M` is strictly greater than `-1`. -/
theorem isHermitian_posDef_add_one_iff {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    (M + 1).PosDef ↔ ∀ i : Fin (Fintype.card V), -1 < mixingEigenvalues M i := by
  have h1 := hM.posDef_one_sub_smul_iff (-1 : ℝ)
  have hmat : (1 : Matrix V V ℝ) - (-1 : ℝ) • M = M + 1 := by
    rw [neg_one_smul, sub_neg_eq_add, add_comm]
  rw [hmat] at h1
  rw [h1]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine ⟨fun h i ↦ ?_, fun h j ↦ ?_⟩
  · have hi := h (e i)
    rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply, ← mixingEigenvalues_apply hM] at hi
    linarith
  · have hj := h (e.symm j)
    rw [mixingEigenvalues_apply hM] at hj
    change (-1 : ℝ) * hM.eigenvalues₀ (e.symm j) < 1
    linarith

/-- If a Hermitian matrix `M` admits an orthonormal eigenbasis with nonincreasing eigenvalues `lam`,
then `mixingEigenvalues M = lam`. -/
theorem mixingEigenvalues_eq_of_orthonormalBasis {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, M *ᵥ ⇑(B k) = lam k • ⇑(B k)) :
    mixingEigenvalues M = lam := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin M
  have hT_std : LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
      (EuclideanSpace.basisFun V ℝ).toBasis T = M := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := by
      apply PiLp.ext; intro x
      simpa [B', T, Matrix.toLpLin_apply] using congr_fun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : M.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    rw [← hT_std, LinearMap.charpoly_toMatrix T (EuclideanSpace.basisFun V ℝ).toBasis,
      ← LinearMap.charpoly_toMatrix T B'.toBasis, hT_B', Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : M.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod] <;> simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (M.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]; simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
      Function.comp_def, RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn, decide_eq_true_eq, ge_iff_le]
    exact hlam (Fin.mk_le_mk.mpr (Nat.le_of_lt hij))
  rw [mixingEigenvalues_def, dite_eq_left hM]
  exact List.ofFn_inj.mp (hM.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

private lemma eigenvectorBasis_dotProduct {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hH : M.IsHermitian) (i j : V) :
    (⇑(hH.eigenvectorBasis i) : V → ℝ) ⬝ᵥ ⇑(hH.eigenvectorBasis j) = if i = j then 1 else 0 := by
  have hinner :
      inner ℝ (hH.eigenvectorBasis i) (hH.eigenvectorBasis j) =
        (⇑(hH.eigenvectorBasis i) : V → ℝ) ⬝ᵥ ⇑(hH.eigenvectorBasis j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [← hinner, orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal]

section MixingEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {M : Matrix V V ℝ}

/-- The sorted eigenvalues of a mixing matrix are nonincreasing (`Antitone`). -/
theorem IsMixingMatrix.antitone_mixingEigenvalues (hM : IsMixingMatrix G M) :
    Antitone (mixingEigenvalues M) := by
  intro i j hij
  rw [mixingEigenvalues_apply hM.isHermitian, mixingEigenvalues_apply hM.isHermitian]
  exact hM.isHermitian.eigenvalues₀_antitone hij

/-- Every eigenvalue of a mixing matrix is at most `1`. -/
theorem IsMixingMatrix.mixingEigenvalues_le_one (hM : IsMixingMatrix G M)
    (i : Fin (Fintype.card V)) :
    mixingEigenvalues M i ≤ 1 :=
  (isHermitian_posSemidef_one_sub_iff hM.isHermitian).mp hM.posSemidef_one_sub i

/-- Every eigenvalue of a mixing matrix is strictly greater than `-1`. -/
theorem IsMixingMatrix.neg_one_lt_mixingEigenvalues (hM : IsMixingMatrix G M)
    (i : Fin (Fintype.card V)) :
    -1 < mixingEigenvalues M i :=
  (isHermitian_posDef_add_one_iff hM.isHermitian).mp hM.posDef_add_one i

/-- The largest eigenvalue of a mixing matrix on a nonempty vertex set equals `1`:
$\lambda_1(M) = 1$. -/
theorem IsMixingMatrix.mixingEigenvalues_zero_eq_one [Nonempty V] (hM : IsMixingMatrix G M) :
    mixingEigenvalues M ⟨0, Fintype.card_pos⟩ = 1 := by
  refine le_antisymm (hM.mixingEigenvalues_le_one _) ?_
  let b := hM.isHermitian.eigenvectorBasis
  let oneVec : EuclideanSpace ℝ V := WithLp.toLp 2 (1 : V → ℝ)
  have hnorm : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = ∑ k : V, (b.repr oneVec k) ^ 2 := by
    calc (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ)
        = ‖oneVec‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [oneVec, dotProduct]
      _ = ‖b.repr oneVec‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ k : V, (b.repr oneVec k) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
  have hrepr : ∀ k : V, b.repr (WithLp.toLp 2 (M *ᵥ (1 : V → ℝ))) k =
      hM.isHermitian.eigenvalues k * b.repr oneVec k := fun k ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, oneVec]
    rw [dotProduct_comm, ← hM.isSymm.dotProduct_mulVec_comm,
      hM.isHermitian.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]
  have hquad : (1 : V → ℝ) ⬝ᵥ (M *ᵥ (1 : V → ℝ)) =
      ∑ k : V, hM.isHermitian.eigenvalues k * (b.repr oneVec k) ^ 2 := by
    calc (1 : V → ℝ) ⬝ᵥ (M *ᵥ (1 : V → ℝ))
        = ⟪oneVec, WithLp.toLp 2 (M *ᵥ (1 : V → ℝ))⟫_ℝ := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      _ = ⟪b.repr oneVec, b.repr (WithLp.toLp 2 (M *ᵥ (1 : V → ℝ)))⟫_ℝ :=
          (b.repr.inner_map_map _ _).symm
      _ = ∑ k : V, hM.isHermitian.eigenvalues k * (b.repr oneVec k) ^ 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          simp only [dotProduct, hrepr]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmax : (1 : V → ℝ) ⬝ᵥ (M *ᵥ (1 : V → ℝ)) ≤
      mixingEigenvalues M ⟨0, Fintype.card_pos⟩ * ((1 : V → ℝ) ⬝ᵥ (1 : V → ℝ)) := by
    rw [hquad, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    have hk : hM.isHermitian.eigenvalues k = mixingEigenvalues M (e.symm k) := by
      rw [mixingEigenvalues_apply hM.isHermitian, Matrix.IsHermitian.eigenvalues]
    rw [hk]
    exact hM.antitone_mixingEigenvalues (Nat.zero_le _)
  have hpos : (0 : ℝ) < (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) := by
    simp [dotProduct, Fintype.card_pos]
  rw [hM.mulVec_one] at hmax
  exact le_of_mul_le_mul_right (by simpa using hmax) hpos

/-- On a nontrivial vertex set, every non-leading eigenvalue `mixingEigenvalues M i` (`0 < i`)
lies strictly in `(-1, 1)`, yielding
$1 = \lambda_1(M) > \lambda_2(M) \ge \dots \ge \lambda_N(M) > -1$. -/
theorem IsMixingMatrix.mixingEigenvalues_mem_Ioo [Nontrivial V] (hM : IsMixingMatrix G M)
    {i : Fin (Fintype.card V)} (hi : 0 < (i : ℕ)) :
    -1 < mixingEigenvalues M i ∧ mixingEigenvalues M i < 1 := by
  refine ⟨hM.neg_one_lt_mixingEigenvalues i, ?_⟩
  have hle : mixingEigenvalues M i ≤ 1 := hM.mixingEigenvalues_le_one i
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hcard : 1 < Fintype.card V := Fintype.one_lt_card
    let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
    have hi₀ : mixingEigenvalues M i₀ = 1 := hM.mixingEigenvalues_zero_eq_one
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let k₀ : V := e i₀
    let k : V := e i
    have hk_ne : k₀ ≠ k := e.injective.ne (Fin.ne_of_val_ne (by dsimp [i₀]; omega))
    let v₀ : V → ℝ := ⇑(hM.isHermitian.eigenvectorBasis k₀)
    let v : V → ℝ := ⇑(hM.isHermitian.eigenvectorBasis k)
    have hv₀_eig : M *ᵥ v₀ = v₀ := by
      have h1 := hM.isHermitian.mulVec_eigenvectorBasis k₀
      have h2 : hM.isHermitian.eigenvalues k₀ = 1 := by
        simpa [Matrix.IsHermitian.eigenvalues, k₀, e, mixingEigenvalues_apply hM.isHermitian]
          using hi₀
      rwa [h2, one_smul] at h1
    have hv_eig : M *ᵥ v = v := by
      have h1 := hM.isHermitian.mulVec_eigenvectorBasis k
      have h2 : hM.isHermitian.eigenvalues k = 1 := by
        simpa [Matrix.IsHermitian.eigenvalues, k, e, mixingEigenvalues_apply hM.isHermitian]
          using heq
      rwa [h2, one_smul] at h1
    obtain ⟨c₀, hc₀⟩ := (hM.ker_one_sub_iff v₀).mp (by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv₀_eig, sub_self])
    obtain ⟨c, hc⟩ := (hM.ker_one_sub_iff v).mp (by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv_eig, sub_self])
    have horth : v₀ ⬝ᵥ v = 0 := by
      simpa [v₀, v, hk_ne] using eigenvectorBasis_dotProduct hM.isHermitian k₀ k
    have hv₀_one : v₀ ⬝ᵥ v₀ = 1 := by
      simpa [v₀] using eigenvectorBasis_dotProduct hM.isHermitian k₀ k₀
    have hv_one : v ⬝ᵥ v = 1 := by
      simpa [v] using eigenvectorBasis_dotProduct hM.isHermitian k k
    have hprod : (Fintype.card V : ℝ) * (c₀ * c) = 0 := by
      have hsum : v₀ ⬝ᵥ v = (Fintype.card V : ℝ) * (c₀ * c) := by
        rw [hc₀, hc]
        simp [dotProduct]
      linarith
    have hc_zero : c₀ = 0 ∨ c = 0 := by
      have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := by positivity
      exact mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hcard_ne)
    rcases hc_zero with rfl | rfl
    · simp [hc₀] at hv₀_one
    · simp [hc] at hv_one

end MixingEigenvalues

end SortedEigenvalues

/-! ### 4. Mixing Rate -/

section MixingRate

/-- The mixing rate $\lambda(M) := \max\{|\lambda_2(M)|, |\lambda_N(M)|\}$ of a real matrix `M`
(defaulting to `0` when `Fintype.card V ≤ 1`). -/
noncomputable def mixingRate {V : Type*} [Fintype V] (M : Matrix V V ℝ) : ℝ :=
  if h : 1 < Fintype.card V then
    max |mixingEigenvalues M ⟨1, h⟩| |mixingEigenvalues M ⟨Fintype.card V - 1, by omega⟩|
  else 0

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».mixingRate`. -/
lemma mixingRate_def {V : Type*} [Fintype V] (M : Matrix V V ℝ) :
    mixingRate M =
      if h : 1 < Fintype.card V then
        max |mixingEigenvalues M ⟨1, h⟩| |mixingEigenvalues M ⟨Fintype.card V - 1, by omega⟩|
      else 0 := rfl

/-- The mixing rate of every matrix is nonnegative. -/
theorem mixingRate_nonneg {V : Type*} [Fintype V] (M : Matrix V V ℝ) :
    0 ≤ mixingRate M := by
  rw [mixingRate_def]
  split_ifs
  · exact le_max_of_le_left (abs_nonneg _)
  · exact le_rfl

/-- An upper bound `r ≥ 0` on the absolute values of all non-leading sorted eigenvalues implies
`mixingRate M ≤ r`. -/
theorem mixingRate_le_of_forall_abs_le {V : Type*} [Fintype V] (M : Matrix V V ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hbound : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |mixingEigenvalues M i| ≤ r) :
    mixingRate M ≤ r := by
  rw [mixingRate_def]
  split_ifs with h
  · exact max_le (hbound ⟨1, h⟩ (by simp)) (hbound ⟨Fintype.card V - 1, by omega⟩ (by simp; omega))
  · exact hr

section MixingMatrixRate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {M : Matrix V V ℝ}

/-- The mixing rate of every mixing matrix lies in `[0, 1)`. -/
theorem IsMixingMatrix.mixingRate_lt_one (hM : IsMixingMatrix G M) :
    0 ≤ mixingRate M ∧ mixingRate M < 1 := by
  refine ⟨mixingRate_nonneg M, ?_⟩
  rw [mixingRate_def]
  split_ifs with h
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h
    have h1 := hM.mixingEigenvalues_mem_Ioo (i := ⟨1, h⟩) (by simp)
    have hlast := hM.mixingEigenvalues_mem_Ioo (i := ⟨Fintype.card V - 1, by omega⟩)
      (by simp; omega)
    exact max_lt (abs_lt.mpr h1) (abs_lt.mpr hlast)
  · exact zero_lt_one

/-- Every non-leading eigenvalue `mixingEigenvalues M i` (`0 < i`) of a mixing matrix satisfies
`|mixingEigenvalues M i| ≤ mixingRate M`. -/
theorem IsMixingMatrix.abs_mixingEigenvalues_le_mixingRate (hM : IsMixingMatrix G M)
    {i : Fin (Fintype.card V)} (hi : 0 < (i : ℕ)) :
    |mixingEigenvalues M i| ≤ mixingRate M := by
  have h : 1 < Fintype.card V := by omega
  rw [mixingRate_def, dite_eq_left h]
  have h_le : mixingEigenvalues M i ≤ mixingEigenvalues M ⟨1, h⟩ :=
    hM.antitone_mixingEigenvalues (Fin.mk_le_mk.mpr hi)
  have h_ge : mixingEigenvalues M ⟨Fintype.card V - 1, by omega⟩ ≤ mixingEigenvalues M i :=
    hM.antitone_mixingEigenvalues (Fin.mk_le_mk.mpr (by omega))
  rcases le_total 0 (mixingEigenvalues M i) with hpos | hneg
  · rw [abs_of_nonneg hpos]
    exact le_max_of_le_left (h_le.trans (le_abs_self _))
  · rw [abs_of_nonpos hneg]
    exact le_max_of_le_right ((neg_le_neg h_ge).trans (neg_le_abs _))

end MixingMatrixRate

end MixingRate

/-! ### 5. Commutation and Contraction Bounds -/

section Contraction

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {M : Matrix V V ℝ}

/-- Right multiplication by `consensusProj V` leaves a mixing matrix invariant: `M * P = P`. -/
theorem IsMixingMatrix.mul_consensusProj (hM : IsMixingMatrix G M) :
    M * consensusProj V = consensusProj V := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [consensusProj_apply, ← Finset.sum_mul]
  have hrow : ∑ w : V, M u w = 1 := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun hM.mulVec_one u
  rw [hrow, one_mul]

/-- Left multiplication by `consensusProj V` leaves a mixing matrix invariant: `P * M = P`. -/
theorem IsMixingMatrix.consensusProj_mul (hM : IsMixingMatrix G M) :
    consensusProj V * M = consensusProj V := by
  calc consensusProj V * M
      = (consensusProj V)ᵀ * Mᵀ := by rw [(isSymm_consensusProj V).eq, hM.isSymm.eq]
    _ = (M * consensusProj V)ᵀ := (Matrix.transpose_mul _ _).symm
    _ = (consensusProj V)ᵀ := by rw [hM.mul_consensusProj]
    _ = consensusProj V := (isSymm_consensusProj V).eq

/-- Right multiplication by `consensusProj V` leaves every power `M ^ j` invariant:
`M ^ j * P = P`. -/
theorem IsMixingMatrix.pow_mul_consensusProj (hM : IsMixingMatrix G M) (j : ℕ) :
    M ^ j * consensusProj V = consensusProj V := by
  induction j with
  | zero => rw [pow_zero, Matrix.one_mul]
  | succ j ih => rw [pow_succ, Matrix.mul_assoc, hM.mul_consensusProj, ih]

/-- Left multiplication by `consensusProj V` leaves every power `M ^ j` invariant:
`P * M ^ j = P`. -/
theorem IsMixingMatrix.consensusProj_mul_pow (hM : IsMixingMatrix G M) (j : ℕ) :
    consensusProj V * M ^ j = consensusProj V := by
  induction j with
  | zero => rw [pow_zero, Matrix.mul_one]
  | succ j ih => rw [pow_succ', ← Matrix.mul_assoc, hM.consensusProj_mul, ih]

/-- Left multiplication of `M ^ j` by `1 - consensusProj V` yields `M ^ j - consensusProj V`. -/
theorem IsMixingMatrix.one_sub_consensusProj_mul_pow (hM : IsMixingMatrix G M) (j : ℕ) :
    (1 - consensusProj V) * M ^ j = M ^ j - consensusProj V := by
  rw [Matrix.sub_mul, Matrix.one_mul, hM.consensusProj_mul_pow j]

/-- Right multiplication of `M ^ j` by `1 - consensusProj V` yields `M ^ j - consensusProj V`. -/
theorem IsMixingMatrix.pow_mul_one_sub_consensusProj (hM : IsMixingMatrix G M) (j : ℕ) :
    M ^ j * (1 - consensusProj V) = M ^ j - consensusProj V := by
  rw [Matrix.mul_sub, Matrix.mul_one, hM.pow_mul_consensusProj j]

/-- For every `j : ℕ`, `M ^ j - consensusProj V` is symmetric. -/
theorem IsMixingMatrix.isSymm_pow_sub_consensusProj (hM : IsMixingMatrix G M) (j : ℕ) :
    (M ^ j - consensusProj V).IsSymm :=
  (hM.isSymm.pow j).sub (isSymm_consensusProj V)

/-- For every `j ≥ 1`, `M ^ j - P = (M - P) ^ j`. -/
theorem IsMixingMatrix.pow_sub_consensusProj_eq (hM : IsMixingMatrix G M) {j : ℕ} (hj : 1 ≤ j) :
    M ^ j - consensusProj V = (M - consensusProj V) ^ j := by
  by_cases hne : Nonempty V
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      rw [pow_succ (M - consensusProj V) (k + 1), ← ih hk, pow_succ M (k + 1)]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        hM.pow_mul_consensusProj (k + 1), hM.consensusProj_mul, consensusProj_mul_consensusProj V]
      abel
  · have : IsEmpty V := not_nonempty_iff.mp hne
    exact Subsingleton.elim _ _

private noncomputable def residualEigVal {W : Type*} [Fintype W] [DecidableEq W]
    {A : Matrix W W ℝ} (hH : A.IsHermitian) (j : ℕ) (k : W) : ℝ :=
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card W))
  if (e.symm k : ℕ) = 0 then 0 else (hH.eigenvalues k) ^ j

private lemma pow_sub_consensusProj_mulVec_eigenvectorBasis
    (hM : IsMixingMatrix G M) (j : ℕ) (k : V) :
    (M ^ j - consensusProj V) *ᵥ ⇑(hM.isHermitian.eigenvectorBasis k) =
      residualEigVal hM.isHermitian j k • ⇑(hM.isHermitian.eigenvectorBasis k) := by
  have : Nonempty V := ⟨k⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hpow : ∀ m : ℕ,
      M ^ m *ᵥ ⇑(hM.isHermitian.eigenvectorBasis k) =
        (hM.isHermitian.eigenvalues k) ^ m • ⇑(hM.isHermitian.eigenvectorBasis k) := fun m ↦ by
    induction m with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mulVec, one_smul]
    | succ m ih =>
      rw [pow_succ, pow_succ, ← Matrix.mulVec_mulVec,
        hM.isHermitian.mulVec_eigenvectorBasis k, Matrix.mulVec_smul, ih, smul_smul, mul_comm]
  rw [Matrix.sub_mulVec, hpow j]
  dsimp only [residualEigVal]
  split_ifs with h0
  · have hi0 : e.symm k = ⟨0, Fintype.card_pos⟩ := Fin.ext h0
    have hlam1 : hM.isHermitian.eigenvalues k = 1 := by
      have h0' := hM.mixingEigenvalues_zero_eq_one
      rw [mixingEigenvalues_apply hM.isHermitian] at h0'
      rw [Matrix.IsHermitian.eigenvalues, hi0, h0']
    have hv_eig : M *ᵥ ⇑(hM.isHermitian.eigenvectorBasis k) =
        ⇑(hM.isHermitian.eigenvectorBasis k) := by
      simpa [hlam1] using hM.isHermitian.mulVec_eigenvectorBasis k
    obtain ⟨c, hc⟩ := (hM.ker_one_sub_iff ⇑(hM.isHermitian.eigenvectorBasis k)).mp (by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv_eig, sub_self])
    have hpv : consensusProj V *ᵥ ⇑(hM.isHermitian.eigenvectorBasis k) =
        ⇑(hM.isHermitian.eigenvectorBasis k) := by
      have hv_eq : (⇑(hM.isHermitian.eigenvectorBasis k) : V → ℝ) = c • (1 : V → ℝ) := by
        ext u; simp [hc]
      rw [hv_eq, Matrix.mulVec_smul, consensusProj_mulVec_one V]
    rw [hpv, hlam1, one_pow, one_smul, sub_self, zero_smul]
  · have hpos : 0 < (e.symm k : ℕ) := Nat.pos_of_ne_zero h0
    have hcard : 1 < Fintype.card V := by omega
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
    have hlt : hM.isHermitian.eigenvalues k < 1 := by
      have hmem := (hM.mixingEigenvalues_mem_Ioo hpos).2
      rwa [mixingEigenvalues_apply hM.isHermitian, ← Matrix.IsHermitian.eigenvalues] at hmem
    have hsum : (1 : V → ℝ) ⬝ᵥ ⇑(hM.isHermitian.eigenvectorBasis k) = 0 := by
      have hdot :
          (1 : V → ℝ) ⬝ᵥ ⇑(hM.isHermitian.eigenvectorBasis k) =
            hM.isHermitian.eigenvalues k *
              ((1 : V → ℝ) ⬝ᵥ ⇑(hM.isHermitian.eigenvectorBasis k)) := by
        calc (1 : V → ℝ) ⬝ᵥ ⇑(hM.isHermitian.eigenvectorBasis k)
            = (M *ᵥ (1 : V → ℝ)) ⬝ᵥ ⇑(hM.isHermitian.eigenvectorBasis k) := by
                rw [hM.mulVec_one]
          _ = (1 : V → ℝ) ⬝ᵥ (M *ᵥ ⇑(hM.isHermitian.eigenvectorBasis k)) := by
                rw [dotProduct_comm, hM.isSymm.dotProduct_mulVec_comm]
          _ = (1 : V → ℝ) ⬝ᵥ
                (hM.isHermitian.eigenvalues k • ⇑(hM.isHermitian.eigenvectorBasis k)) := by
                rw [hM.isHermitian.mulVec_eigenvectorBasis k]
          _ = hM.isHermitian.eigenvalues k *
                ((1 : V → ℝ) ⬝ᵥ ⇑(hM.isHermitian.eigenvectorBasis k)) :=
                dotProduct_smul _ _ _
      by_contra hne
      have hmul :
          (1 - hM.isHermitian.eigenvalues k) *
            ((1 : V → ℝ) ⬝ᵥ ⇑(hM.isHermitian.eigenvectorBasis k)) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h1 | h2
      · linarith
      · exact hne h2
    have hpv : consensusProj V *ᵥ ⇑(hM.isHermitian.eigenvectorBasis k) = 0 := by
      ext u
      rw [consensusProj_mulVec_apply]
      have hsum' : ∑ w : V, (hM.isHermitian.eigenvectorBasis k) w = 0 := by
        simpa [dotProduct] using hsum
      simp [hsum']
    rw [hpv, sub_zero]

private lemma abs_residualEigVal_le_mixingRate_pow
    (hM : IsMixingMatrix G M) (j : ℕ) (k : V) :
    |residualEigVal hM.isHermitian j k| ≤ mixingRate M ^ j := by
  dsimp only [residualEigVal]
  split_ifs with h0
  · simp [pow_nonneg (mixingRate_nonneg M) j]
  · have hpos : 0 < (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) |>.symm k : ℕ) :=
      Nat.pos_of_ne_zero h0
    have habs : |hM.isHermitian.eigenvalues k| ≤ mixingRate M := by
      have hle := hM.abs_mixingEigenvalues_le_mixingRate hpos
      rwa [mixingEigenvalues_apply hM.isHermitian, ← Matrix.IsHermitian.eigenvalues] at hle
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) habs j

open scoped Matrix.Norms.L2Operator in
/-- Spectral ($L^2$ operator) norm contraction: for every `j : ℕ`,
`‖M ^ j - consensusProj V‖ ≤ mixingRate M ^ j`. -/
theorem IsMixingMatrix.l2_opNorm_pow_sub_consensusProj_le (hM : IsMixingMatrix G M) (j : ℕ) :
    ‖M ^ j - consensusProj V‖ ≤ mixingRate M ^ j := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (mixingRate_nonneg M) j) fun x ↦ ?_
  let b := hM.isHermitian.eigenvectorBasis
  have hA_symm : (M ^ j - consensusProj V).IsSymm :=
    (hM.isSymm.pow j).sub (isSymm_consensusProj V)
  have hrepr : ∀ k : V,
      b.repr (WithLp.toLp 2 ((M ^ j - consensusProj V) *ᵥ x.ofLp)) k =
        residualEigVal hM.isHermitian j k * b.repr x k := fun k ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [dotProduct_comm, ← hA_symm.dotProduct_mulVec_comm,
      pow_sub_consensusProj_mulVec_eigenvectorBasis hM j k, dotProduct_smul, smul_eq_mul]
  have hsq : ‖WithLp.toLp 2 ((M ^ j - consensusProj V) *ᵥ x.ofLp)‖ ^ 2 ≤
      (mixingRate M ^ j * ‖x‖) ^ 2 := by
    have hnorm_Ax : ‖WithLp.toLp 2 ((M ^ j - consensusProj V) *ᵥ x.ofLp)‖ ^ 2 =
        ∑ k : V, (residualEigVal hM.isHermitian j k * b.repr x k) ^ 2 := by
      rw [← LinearIsometryEquiv.norm_map b.repr, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Real.norm_eq_abs, sq_abs, hrepr k]
    have hnorm_x : ‖x‖ ^ 2 = ∑ k : V, (b.repr x k) ^ 2 := by
      rw [← LinearIsometryEquiv.norm_map b.repr x, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm_Ax, mul_pow, hnorm_x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_residualEigVal_le_mixingRate_pow hM j k) 2
  change ‖WithLp.toLp 2 ((M ^ j - consensusProj V) *ᵥ x.ofLp)‖ ≤ mixingRate M ^ j * ‖x‖
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (pow_nonneg (mixingRate_nonneg M) j) (norm_nonneg x))).mp hsq

private lemma sum_norm_sq_eigenvectorBasis_smul {W E : Type*} [Fintype W] [DecidableEq W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : Matrix W W ℝ} (hH : A.IsHermitian)
    (X : W → E) :
    ∑ k : W, ‖∑ u : W, (hH.eigenvectorBasis k).ofLp u • X u‖ ^ 2 = ∑ u : W, ‖X u‖ ^ 2 := by
  let b := hH.eigenvectorBasis
  have horth : ∀ u w : W, ∑ k : W, (b k).ofLp u * (b k).ofLp w = if u = w then 1 else 0 := by
    intro u w
    let U : Matrix W W ℝ := (hH.eigenvectorUnitary : Matrix W W ℝ)
    have hU : (U * star U) u w = (1 : Matrix W W ℝ) u w := by
      rw [Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2]
    rw [Matrix.mul_apply, Matrix.one_apply] at hU
    simpa [U, Matrix.star_apply, hH.eigenvectorUnitary_apply, b] using hU
  have hterm : ∀ k : W,
      ‖∑ u : W, (b k).ofLp u • X u‖ ^ 2 =
        ∑ u : W, ∑ w : W, ((b k).ofLp u * (b k).ofLp w) * ⟪X u, X w⟫_ℝ := fun k ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  change ∑ k : W, ‖∑ u : W, (b k).ofLp u • X u‖ ^ 2 = ∑ u : W, ‖X u‖ ^ 2
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner_u :
      (∑ w : W, ∑ k : W, ((b k).ofLp u * (b k).ofLp w) * ⟪X u, X w⟫_ℝ) =
        ∑ w : W, (if u = w then 1 else 0) * ⟪X u, X w⟫_ℝ := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Finset.sum_mul, horth u w]
  rw [hinner_u, Finset.sum_eq_single u]
  · simp
  · intro w _ hwu
    simp [Ne.symm hwu]
  · intro hu
    exact False.elim (hu (Finset.mem_univ u))

/-- Coordinate-free Hilbert-space Frobenius contraction: for any real inner product space `E`,
vertex family `X : V → E`, and `j : ℕ`,
`Real.sqrt (∑ v : V, ‖∑ u : V, (M ^ j - consensusProj V) u v • X u‖ ^ 2) ≤
Real.sqrt (∑ u : V, ‖X u‖ ^ 2) * mixingRate M ^ j`. -/
theorem IsMixingMatrix.sqrt_sum_norm_sq_mulVec_pow_sub_proj_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hM : IsMixingMatrix G M) (X : V → E) (j : ℕ) :
    Real.sqrt (∑ v : V, ‖∑ u : V, (M ^ j - consensusProj V) u v • X u‖ ^ 2) ≤
      Real.sqrt (∑ u : V, ‖X u‖ ^ 2) * mixingRate M ^ j := by
  let b := hM.isHermitian.eigenvectorBasis
  have hproj : ∀ k : V,
      ∑ v : V, (b k).ofLp v • ∑ u : V, (M ^ j - consensusProj V) u v • X u =
        residualEigVal hM.isHermitian j k • ∑ u : V, (b k).ofLp u • X u := fun k ↦ by
    calc ∑ v : V, (b k).ofLp v • ∑ u : V, (M ^ j - consensusProj V) u v • X u
        = ∑ v : V, ∑ u : V, ((b k).ofLp v * (M ^ j - consensusProj V) u v) • X u :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun u _ ↦ smul_smul _ _ _
      _ = ∑ u : V, ∑ v : V, ((M ^ j - consensusProj V) u v * (b k).ofLp v) • X u := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
            rw [mul_comm]
      _ = ∑ u : V, ((M ^ j - consensusProj V) *ᵥ ⇑(b k)) u • X u :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [← Finset.sum_smul]
            rfl
      _ = ∑ u : V, (residualEigVal hM.isHermitian j k * (b k).ofLp u) • X u :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [pow_sub_consensusProj_mulVec_eigenvectorBasis hM j k]
            rfl
      _ = residualEigVal hM.isHermitian j k • ∑ u : V, (b k).ofLp u • X u := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ (smul_smul _ _ _).symm
  have hsq :
      ∑ v : V, ‖∑ u : V, (M ^ j - consensusProj V) u v • X u‖ ^ 2 ≤
        (mixingRate M ^ j) ^ 2 * ∑ u : V, ‖X u‖ ^ 2 := by
    rw [← sum_norm_sq_eigenvectorBasis_smul hM.isHermitian
          (fun v ↦ ∑ u : V, (M ^ j - consensusProj V) u v • X u),
      ← sum_norm_sq_eigenvectorBasis_smul hM.isHermitian X, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hproj k, norm_smul, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_residualEigVal_le_mixingRate_pow hM j k) 2)
      (sq_nonneg _)
  calc Real.sqrt (∑ v : V, ‖∑ u : V, (M ^ j - consensusProj V) u v • X u‖ ^ 2)
      ≤ Real.sqrt ((mixingRate M ^ j) ^ 2 * ∑ u : V, ‖X u‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((mixingRate M ^ j) ^ 2) * Real.sqrt (∑ u : V, ‖X u‖ ^ 2) :=
        Real.sqrt_mul (sq_nonneg _) _
    _ = mixingRate M ^ j * Real.sqrt (∑ u : V, ‖X u‖ ^ 2) := by
        rw [Real.sqrt_sq (pow_nonneg (mixingRate_nonneg M) j)]
    _ = Real.sqrt (∑ u : V, ‖X u‖ ^ 2) * mixingRate M ^ j := mul_comm _ _

open scoped Matrix.Norms.Frobenius in
/-- Matrix Frobenius-norm contraction: for any `A : Matrix (Fin d) V ℝ` and `j : ℕ`,
`‖A * (M ^ j - consensusProj V)‖ ≤ ‖A‖ * mixingRate M ^ j`. -/
theorem IsMixingMatrix.frobenius_norm_mul_pow_sub_proj_le
    {d : ℕ} (hM : IsMixingMatrix G M) (A : Matrix (Fin d) V ℝ) (j : ℕ) :
    ‖A * (M ^ j - consensusProj V)‖ ≤ ‖A‖ * mixingRate M ^ j := by
  let X : V → EuclideanSpace ℝ (Fin d) := fun u ↦ WithLp.toLp 2 (fun k : Fin d ↦ A k u)
  have hA_norm : ‖A‖ = Real.sqrt (∑ u : V, ‖X u‖ ^ 2) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [X]
  have hAB_norm :
      ‖A * (M ^ j - consensusProj V)‖ =
        Real.sqrt (∑ v : V, ‖∑ u : V, (M ^ j - consensusProj V) u v • X u‖ ^ 2) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk :
        (∑ u : V, (M ^ j - consensusProj V) u v • X u).ofLp k =
          (A * (M ^ j - consensusProj V)) k v := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, X, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
    rw [hk, Real.rpow_two]
  rw [hAB_norm, hA_norm]
  exact hM.sqrt_sum_norm_sq_mulVec_pow_sub_proj_le X j

end Contraction

/-! ### 6. Non-Vacuity Witness on $K_2$ -/

section Witness

/-- Concrete symmetric mixing matrix on $K_2 = \top : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ 2)$
with diagonal entries `3 / 4` and off-diagonal entries `1 / 4`. -/
noncomputable def witnessMixingMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 3 / 4 else 1 / 4

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».witnessMixingMatrix`. -/
lemma witnessMixingMatrix_def :
    witnessMixingMatrix = Matrix.of fun i j ↦ if i = j then 3 / 4 else 1 / 4 := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2112.15486».witnessMixingMatrix`. -/
@[simp, grind =]
lemma witnessMixingMatrix_apply (i j : Fin 2) :
    witnessMixingMatrix i j = if i = j then 3 / 4 else 1 / 4 := rfl

private lemma isHermitian_witnessMixingMatrix : witnessMixingMatrix.IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp [eq_comm]

/-- The sorted eigenvalues of `witnessMixingMatrix` are `1` and `1 / 2`. -/
theorem mixingEigenvalues_witnessMixingMatrix :
    mixingEigenvalues witnessMixingMatrix = ![1, 1 / 2] := by
  have hchar :
      witnessMixingMatrix.charpoly =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (1 / 2)) := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [witnessMixingMatrix_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    have htr : (3 / 4 : ℝ) + 3 / 4 = 1 + 1 / 2 := by norm_num
    have hdet : (3 / 4 : ℝ) * (3 / 4) - (1 / 4) * (1 / 4) = 1 * (1 / 2) := by norm_num
    rw [htr, hdet, map_add, map_mul]
    ring
  have hroots : witnessMixingMatrix.charpoly.roots = ({1, 1 / 2} : Multiset ℝ) := by
    rw [hchar, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero (1 / 2))),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hsort := isHermitian_witnessMixingMatrix.sort_roots_charpoly_eq_eigenvalues₀
  have hlist :
      (witnessMixingMatrix.charpoly.roots.map RCLike.re).sort (· ≥ ·) =
        List.ofFn (![1, 1 / 2] : Fin 2 → ℝ) := by
    rw [hroots]
    change ([(1 : ℝ), 1 / 2] : Multiset ℝ).sort (· ≥ ·) = [1, 1 / 2]
    rw [Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, decide_eq_true_eq,
      ge_iff_le, List.Pairwise.nil, and_true]
    norm_num
  rw [mixingEigenvalues_def, dite_eq_left isHermitian_witnessMixingMatrix]
  exact List.ofFn_inj.mp (hsort.symm.trans hlist)

/-- `witnessMixingMatrix` is a valid mixing matrix on the complete graph
`⊤ : SimpleGraph (Fin 2)`. -/
theorem isMixingMatrix_witness_fin_two :
    IsMixingMatrix (⊤ : SimpleGraph (Fin 2)) witnessMixingMatrix := by
  rw [isMixingMatrix_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij hadj
    exact False.elim (hadj hij)
  · intro i j _
    rw [witnessMixingMatrix_apply]
    split_ifs <;> norm_num
  · ext i j
    simp [eq_comm]
  · intro x
    refine ⟨?_, ?_⟩
    · intro hx
      refine ⟨x 0, ?_⟩
      ext i
      have h0 : ((1 - witnessMixingMatrix) *ᵥ x) 0 = 0 := congr_fun hx 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.one_apply, witnessMixingMatrix_apply, Fin.isValue, ↓reduceIte, zero_ne_one] at h0
      fin_cases i
      · rfl
      · change x 1 = x 0
        linarith
    · rintro ⟨c, rfl⟩
      ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
          Matrix.one_apply, witnessMixingMatrix_apply] <;>
        norm_num
  · rw [isHermitian_posSemidef_one_sub_iff isHermitian_witnessMixingMatrix,
      mixingEigenvalues_witnessMixingMatrix]
    intro i
    fin_cases i
    · change (1 : ℝ) ≤ 1; norm_num
    · change (1 / 2 : ℝ) ≤ 1; norm_num
  · rw [isHermitian_posDef_add_one_iff isHermitian_witnessMixingMatrix,
      mixingEigenvalues_witnessMixingMatrix]
    intro i
    fin_cases i
    · change (-1 : ℝ) < 1; norm_num
    · change (-1 : ℝ) < 1 / 2; norm_num

/-- The mixing rate of `witnessMixingMatrix` is `1 / 2`. -/
theorem mixingRate_witness_fin_two : mixingRate witnessMixingMatrix = 1 / 2 := by
  rw [mixingRate_def]
  split_ifs with h
  · have h1 : mixingEigenvalues witnessMixingMatrix ⟨1, h⟩ = 1 / 2 :=
      congrFun mixingEigenvalues_witnessMixingMatrix 1
    have h2 : mixingEigenvalues witnessMixingMatrix ⟨Fintype.card (Fin 2) - 1, by omega⟩ = 1 / 2 :=
      congrFun mixingEigenvalues_witnessMixingMatrix 1
    rw [h1, h2]
    norm_num
  · exfalso
    exact h (by decide)

end Witness

end Papers.arxiv_2112_15486

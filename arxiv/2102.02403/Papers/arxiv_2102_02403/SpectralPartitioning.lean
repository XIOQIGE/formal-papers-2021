module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandini Negi, Aranya Chakrabortty,
   "Optimal Co-Designs of Communication and Control in Bandwidth-Constrained Cyber-Physical
   Systems", arXiv:2102.02403 (v1), https://arxiv.org/abs/2102.02403. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SpectralGraph.WeightedRayleigh
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2102_02403.StabilityLyapunov
public import Papers.arxiv_2102_02403.TopologyRedesign

import Mathlib.Tactic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral Partitioning, Optimization O3, Optimal Partitioning, and Multi-CN Refinement

This module formalizes Section VI-C
(``–``), **Algorithm 2a**
(``), **Algorithm 2b** (``),
optimization program **O3** (`MAIN.tex:815-817`), and recursive multi-CN refinement (`MAIN.tex:818`)
of Nandini Negi and Aranya Chakrabortty, *Optimal Co-Designs of Communication and Control in
Bandwidth-Constrained Cyber-Physical Systems* (`arXiv:2102.02403v1`).

## Main declarations

- `bipartiteGainMatrix`, `absBipartiteGainMatrix`: symmetrized bipartite gain matrix and Laplacian.
- `fiedlerEigIdx`, `smallestPosEigIdx`, `fiedlerVector`, `absBipartiteGainMatrix_fiedler_spec`:
  Fiedler eigenvector extraction for connected symmetric weight graphs (`0 < a(A) \le \lambda_1`).
- `wfVec`, `wlVec`, `spectralRowPerm`, `spectralColPerm`, `spectralTwoCnInitTopology`: descending
  Fiedler permutations and initial balanced `2`-CN topology (**Algorithm 2a**).
- `o3BandwidthCost`, `o3TotalDelay`, `o3DelayRatio`, `o3Cost`, `o3Feasible`, `isOptimalO3`,
  `TwoCnSplit`, `twoCnSplitEquiv`, `exists_optimal_twoCnSplit`: program **O3** and **Algorithm 2b**.
- `splitDiagonalCnBlock`, `splitCrossCnBlock`, `exists_cn_refinement`, `exists_optimal_o3_over_ncn`:
  recursive CN subdivision and selection over `2 \le \mathcal{N} \le \mathcal{N}_m`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

open scoped Matrix MatrixOrder InnerProductSpace

/-! ### 1. Bipartite Gain Matrix, Weighted Laplacian, and Fiedler Eigenvector -/

section BipartiteLaplacianAndFiedler

/-- Symmetrized `(m + n) × (m + n)` bipartite gain matrix `[0, K; Kᵀ, 0]`. -/
def bipartiteGainMatrix {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 K Kᵀ 0

theorem bipartiteGainMatrix_def {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) :
    bipartiteGainMatrix K = Matrix.fromBlocks 0 K Kᵀ 0 := rfl

@[simp]
theorem bipartiteGainMatrix_inl_inl {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (i j : Fin m) :
    bipartiteGainMatrix K (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp]
theorem bipartiteGainMatrix_inl_inr {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (j : Fin n) :
    bipartiteGainMatrix K (Sum.inl i) (Sum.inr j) = K i j := rfl

@[simp]
theorem bipartiteGainMatrix_inr_inl {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (i : Fin n)
    (j : Fin m) :
    bipartiteGainMatrix K (Sum.inr i) (Sum.inl j) = K j i := rfl

@[simp]
theorem bipartiteGainMatrix_inr_inr {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    bipartiteGainMatrix K (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- Entrywise absolute value of the bipartite gain matrix, yielding a symmetric nonnegative
edge-weight matrix for general signed `K`. -/
def absBipartiteGainMatrix {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.of fun i j ↦ |bipartiteGainMatrix K i j|

theorem absBipartiteGainMatrix_def {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) :
    absBipartiteGainMatrix K = Matrix.of fun i j ↦ |bipartiteGainMatrix K i j| := rfl

@[simp]
theorem absBipartiteGainMatrix_apply {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (i j : Fin m ⊕ Fin n) :
    absBipartiteGainMatrix K i j = |bipartiteGainMatrix K i j| := rfl

/-- Symmetry of `bipartiteGainMatrix K`. -/
theorem isSymm_bipartiteGainMatrix {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) :
    (bipartiteGainMatrix K).IsSymm := by
  ext i j
  cases i <;> cases j <;> simp

/-- Symmetry of the out-Laplacian of `bipartiteGainMatrix K`. -/
theorem isSymm_outLaplacian_bipartiteGainMatrix {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) :
    (bipartiteGainMatrix K).outLaplacian.IsSymm :=
  (Matrix.isSymm_outLaplacian_iff (bipartiteGainMatrix K)).mpr (isSymm_bipartiteGainMatrix K)

/-- Constant vectors lie in the kernel of `(bipartiteGainMatrix K).outLaplacian`. -/
theorem outLaplacian_bipartiteGainMatrix_mulVec_const {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (c : ℝ) :
    (bipartiteGainMatrix K).outLaplacian *ᵥ (fun _ ↦ c) = 0 :=
  Matrix.outLaplacian_mulVec_const (bipartiteGainMatrix K) c

/-- Nonnegativity of `absBipartiteGainMatrix K`. -/
theorem absBipartiteGainMatrix_nonneg {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (i j : Fin m ⊕ Fin n) :
    0 ≤ absBipartiteGainMatrix K i j :=
  abs_nonneg _

/-- Symmetry of `absBipartiteGainMatrix K`. -/
theorem isSymm_absBipartiteGainMatrix {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) :
    (absBipartiteGainMatrix K).IsSymm := by
  ext i j
  cases i <;> cases j <;> simp

/-- Positive semidefiniteness of the out-Laplacian of `absBipartiteGainMatrix K`. -/
theorem posSemidef_outLaplacian_absBipartiteGainMatrix {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ) :
    (absBipartiteGainMatrix K).outLaplacian.PosSemidef := by
  have hsymm := isSymm_absBipartiteGainMatrix K
  rw [← Matrix.symOutLaplacian_eq_of_isSymm hsymm]
  exact Matrix.posSemidef_symOutLaplacian_of_isWeightBalanced
    (absBipartiteGainMatrix_nonneg K) hsymm.isWeightBalanced

/-- Agreement of `absBipartiteGainMatrix K` with `bipartiteGainMatrix K` when `K` has
nonnegative entries. -/
theorem absBipartiteGainMatrix_eq_of_nonneg {m n : ℕ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hK : ∀ i j, 0 ≤ K i j) :
    absBipartiteGainMatrix K = bipartiteGainMatrix K := by
  ext i j
  cases i <;> cases j <;> simp [abs_of_nonneg, hK]

/-- Canonical ascending index `1` corresponding to the Fiedler eigenvalue when
`2 ≤ Fintype.card V`. -/
def fiedlerEigIdx (V : Type*) [Fintype V] (hcard : 2 ≤ Fintype.card V) :
    Fin (Fintype.card V) :=
  ⟨1, by omega⟩

/-- Smallest index `i : Fin (Fintype.card V)` at which the ascending eigenvalue of `L` is
strictly positive, defaulting to `⟨0, _⟩` when no strictly positive eigenvalue exists. -/
noncomputable def smallestPosEigIdx {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {L : Matrix V V ℝ} (hL : L.IsHermitian) : Fin (Fintype.card V) :=
  let _ := Classical.decPred fun i : Fin (Fintype.card V) ↦ 0 < hL.eigenvaluesInc i
  let S : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter fun i ↦ 0 < hL.eigenvaluesInc i
  if h : S.Nonempty then S.min' h else ⟨0, Fintype.card_pos⟩

/-- Orthonormal eigenvector of a Hermitian matrix `L` associated with `smallestPosEigIdx hL`
(for connected nonnegative symmetric graph Laplacians, the Fiedler eigenvector). -/
noncomputable def fiedlerVector {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {L : Matrix V V ℝ} (hL : L.IsHermitian) : V → ℝ :=
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  ⇑(hL.eigenvectorBasis (e (smallestPosEigIdx hL).rev))

/-- Symmetry of `A` implies `A.outLaplacian` is Hermitian. -/
theorem outLaplacian_isHermitian_of_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hSymm : A.IsSymm) : A.outLaplacian.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_outLaplacian_iff A).mpr hSymm)

private lemma eigenvectorBasis_unit_dot {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.IsHermitian) (k : V) :
    (⇑(hL.eigenvectorBasis k) : V → ℝ) ⬝ᵥ ⇑(hL.eigenvectorBasis k) = 1 := by
  have hnorm : ‖hL.eigenvectorBasis k‖ ^ 2 = 1 := by
    rw [hL.eigenvectorBasis.orthonormal.1 k, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hnorm
  simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hnorm

private lemma eigenvectorBasis_ortho_dot {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.IsHermitian) {k₁ k₂ : V} (hne : k₁ ≠ k₂) :
    (⇑(hL.eigenvectorBasis k₁) : V → ℝ) ⬝ᵥ ⇑(hL.eigenvectorBasis k₂) = 0 := by
  have h0 : ⟪hL.eigenvectorBasis k₁, hL.eigenvectorBasis k₂⟫_ℝ = 0 :=
    hL.eigenvectorBasis.orthonormal.2 hne
  simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using h0

/-- For any symmetric nonnegative weight matrix `A` on a nonempty vertex set, the smallest
ascending eigenvalue of `A.outLaplacian` is `0`. -/
theorem outLaplacian_eigenvaluesInc_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (hSymm : A.IsSymm) :
    let hL := outLaplacian_isHermitian_of_isSymm hSymm
    hL.eigenvaluesInc ⟨0, Fintype.card_pos⟩ = 0 := by
  intro hL
  have hpsd : A.outLaplacian.PosSemidef := by
    rw [← Matrix.symOutLaplacian_eq_of_isSymm hSymm]
    exact Matrix.posSemidef_symOutLaplacian_of_isWeightBalanced hA hSymm.isWeightBalanced
  have hge : 0 ≤ hL.eigenvaluesInc ⟨0, Fintype.card_pos⟩ :=
    hpsd.eigenvaluesInc_nonneg ⟨0, Fintype.card_pos⟩
  have hones_ne : (fun _ : V ↦ (1 : ℝ)) ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    intro h0
    exact one_ne_zero (congrFun h0 v₀)
  have hle : hL.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤
      Matrix.rayleighQuotient A.outLaplacian (fun _ : V ↦ (1 : ℝ)) :=
    hL.eigenvaluesInc_zero_le_rayleighQuotient hones_ne
  rw [Matrix.rayleighQuotient_def, A.outLaplacian_mulVec_const 1, dotProduct_zero, zero_div] at hle
  exact le_antisymm hle hge

private lemma sum_eigenvector_eq_zero_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (hSymm : A.IsSymm)
    (hconn : A.supportSimpleGraph.Connected) {k : Fin (Fintype.card V)}
    (hk : k ≠ ⟨0, Fintype.card_pos⟩) :
    let hL := outLaplacian_isHermitian_of_isSymm hSymm
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    ∑ v : V, (hL.eigenvectorBasis (e k.rev) : V → ℝ) v = 0 := by
  intro hL e
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let u₀ : V → ℝ := ⇑(hL.eigenvectorBasis (e i₀.rev))
  have hu₀_dot : u₀ ⬝ᵥ u₀ = 1 := eigenvectorBasis_unit_dot hL _
  have heig0 : hL.eigenvalues (e i₀.rev) = 0 := by
    rw [hL.eigenvalues_apply_equivOfCardEq]
    simpa [Matrix.IsHermitian.eigenvaluesInc_def, i₀] using
      outLaplacian_eigenvaluesInc_zero hA hSymm
  have hLu₀ : A.outLaplacian *ᵥ u₀ = 0 := by
    rw [show A.outLaplacian *ᵥ u₀ = hL.eigenvalues (e i₀.rev) • u₀ from
      hL.mulVec_eigenvectorBasis (e i₀.rev), heig0, zero_smul]
  have hsc : A.IsStronglyConnected := hSymm.isStronglyConnected_iff_connected.mpr hconn
  obtain ⟨c, hc⟩ := Matrix.eq_const_of_outLaplacian_mulVec_eq_zero hA hsc hLu₀
  have hc_ne : c ≠ 0 := by
    rintro rfl
    have hz : (fun _ : V ↦ (0 : ℝ)) ⬝ᵥ (fun _ : V ↦ (0 : ℝ)) = 0 := by simp [dotProduct]
    rw [hc, hz] at hu₀_dot
    exact zero_ne_one hu₀_dot
  have hortho : u₀ ⬝ᵥ ⇑(hL.eigenvectorBasis (e k.rev)) = 0 :=
    eigenvectorBasis_ortho_dot hL (e.injective.ne (fun h ↦ hk (Fin.rev_injective h).symm))
  have hmul : c * ∑ v : V, (hL.eigenvectorBasis (e k.rev) : V → ℝ) v = 0 := by
    simpa [hc, dotProduct, Finset.mul_sum] using hortho
  exact (mul_eq_zero.mp hmul).resolve_left hc_ne

/-- For any symmetric nonnegative weight matrix `A` on a nontrivial connected graph
(`2 ≤ Fintype.card V`), the algebraic connectivity bounds the second ascending eigenvalue from
below, `A.algebraicConnectivity ≤ hL.eigenvaluesInc ⟨1, _⟩`, whence `0 < hL.eigenvaluesInc ⟨1, _⟩`
and `smallestPosEigIdx hL = fiedlerEigIdx V hcard`. -/
theorem outLaplacian_fiedler_eigenvalue_spec {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hcard : 2 ≤ Fintype.card V) (hA : ∀ i j, 0 ≤ A i j)
    (hSymm : A.IsSymm) (hconn : A.supportSimpleGraph.Connected) :
    let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let hL := outLaplacian_isHermitian_of_isSymm hSymm
    let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
    let i₁ : Fin (Fintype.card V) := fiedlerEigIdx V hcard
    hL.eigenvaluesInc i₀ = 0 ∧
      A.algebraicConnectivity ≤ hL.eigenvaluesInc i₁ ∧
      0 < hL.eigenvaluesInc i₁ ∧
      smallestPosEigIdx hL = i₁ := by
  intro _ hL i₀ i₁
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h0_eq : hL.eigenvaluesInc i₀ = 0 := outLaplacian_eigenvaluesInc_zero hA hSymm
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let u₁ : V → ℝ := ⇑(hL.eigenvectorBasis (e i₁.rev))
  have hu₁_dot : u₁ ⬝ᵥ u₁ = 1 := eigenvectorBasis_unit_dot hL _
  have heig1 : hL.eigenvalues (e i₁.rev) = hL.eigenvaluesInc i₁ := by
    rw [hL.eigenvalues_apply_equivOfCardEq]; rfl
  have hne01 : i₁ ≠ ⟨0, Fintype.card_pos⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp [i₁, fiedlerEigIdx] at this
  have hsum_u₁ : ∑ v : V, u₁ v = 0 := sum_eigenvector_eq_zero_of_connected hA hSymm hconn hne01
  have hray := A.algebraicConnectivity_mul_dotProduct_le_outLaplacian hA hSymm.isWeightBalanced
    hsum_u₁
  have hLu₁ : A.outLaplacian *ᵥ u₁ = hL.eigenvaluesInc i₁ • u₁ := by
    rw [← heig1]; exact hL.mulVec_eigenvectorBasis (e i₁.rev)
  rw [hLu₁, dotProduct_smul, smul_eq_mul, hu₁_dot, mul_one, mul_one] at hray
  have h1_pos : 0 < hL.eigenvaluesInc i₁ :=
    lt_of_lt_of_le (hSymm.algebraicConnectivity_pos_of_connected hA hconn) hray
  have hmin_eq : smallestPosEigIdx hL = i₁ := by
    classical
    let S : Finset (Fin (Fintype.card V)) :=
      Finset.univ.filter fun i ↦ 0 < hL.eigenvaluesInc i
    have hi₁_mem : i₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1_pos⟩
    have hSne : S.Nonempty := ⟨i₁, hi₁_mem⟩
    have hSmin : ∀ j ∈ S, i₁ ≤ j := fun j hj ↦ by
      have hjpos : 0 < hL.eigenvaluesInc j := (Finset.mem_filter.mp hj).2
      have hj_ne0 : j ≠ i₀ := fun h ↦ by subst h; linarith [h0_eq]
      change (1 : ℕ) ≤ j.val
      have hv : j.val ≠ 0 := fun hv0 ↦ hj_ne0 (Fin.ext hv0)
      omega
    have heq_min : S.min' hSne = i₁ := le_antisymm (Finset.min'_le S i₁ hi₁_mem)
      (Finset.le_min' S hSne i₁ hSmin)
    rw [smallestPosEigIdx]
    split_ifs with hs
    · convert heq_min
    · exact absurd hSne hs
  exact ⟨h0_eq, hray, h1_pos, hmin_eq⟩

/-- Eigenvalue, unit-norm, and mean-zero properties of `fiedlerVector hL` on a nontrivial
connected symmetric nonnegative weight graph. -/
theorem fiedlerVector_spec {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hcard : 2 ≤ Fintype.card V) (hA : ∀ i j, 0 ≤ A i j) (hSymm : A.IsSymm)
    (hconn : A.supportSimpleGraph.Connected) :
    let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let hL := outLaplacian_isHermitian_of_isSymm hSymm
    let w := fiedlerVector hL
    let lam₁ := hL.eigenvaluesInc (fiedlerEigIdx V hcard)
    0 < lam₁ ∧
      A.algebraicConnectivity ≤ lam₁ ∧
      A.outLaplacian *ᵥ w = lam₁ • w ∧
      w ⬝ᵥ w = 1 ∧
      ∑ v : V, w v = 0 := by
  intro _ hL w lam₁
  obtain ⟨_, hray, h1_pos, hmin⟩ := outLaplacian_fiedler_eigenvalue_spec hcard hA hSymm hconn
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i₁ : Fin (Fintype.card V) := fiedlerEigIdx V hcard
  have hw_eq : w = ⇑(hL.eigenvectorBasis (e i₁.rev)) := by
    simp only [w, fiedlerVector, hmin, e, i₁]
  have heig1 : hL.eigenvalues (e i₁.rev) = lam₁ := by
    rw [hL.eigenvalues_apply_equivOfCardEq]; rfl
  have hLw : A.outLaplacian *ᵥ w = lam₁ • w := by
    rw [hw_eq, ← heig1]; exact hL.mulVec_eigenvectorBasis (e i₁.rev)
  have hw_dot : w ⬝ᵥ w = 1 := by
    rw [hw_eq]; exact eigenvectorBasis_unit_dot hL _
  have hne01 : i₁ ≠ ⟨0, Fintype.card_pos⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp [i₁, fiedlerEigIdx] at this
  have hsum_w : ∑ v : V, w v = 0 := by
    rw [hw_eq]; exact sum_eigenvector_eq_zero_of_connected hA hSymm hconn hne01
  exact ⟨h1_pos, hray, hLw, hw_dot, hsum_w⟩

/-- Specialization of `fiedlerVector_spec` to `absBipartiteGainMatrix K` when `1 ≤ m` and `1 ≤ n`
and the bipartite support graph is connected. -/
theorem absBipartiteGainMatrix_fiedler_spec {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (K : Matrix (Fin m) (Fin n) ℝ)
    (hconn : (absBipartiteGainMatrix K).supportSimpleGraph.Connected) :
    let hcard : 2 ≤ Fintype.card (Fin m ⊕ Fin n) := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
    let _ : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl ⟨0, hm⟩⟩
    let hL := outLaplacian_isHermitian_of_isSymm (isSymm_absBipartiteGainMatrix K)
    let w := fiedlerVector hL
    let lam₁ := hL.eigenvaluesInc (fiedlerEigIdx (Fin m ⊕ Fin n) hcard)
    0 < lam₁ ∧
      (absBipartiteGainMatrix K).algebraicConnectivity ≤ lam₁ ∧
      (absBipartiteGainMatrix K).outLaplacian *ᵥ w = lam₁ • w ∧
      w ⬝ᵥ w = 1 ∧
      ∑ v : Fin m ⊕ Fin n, w v = 0 := by
  intro hcard _ hL w lam₁
  simpa only using @fiedlerVector_spec (Fin m ⊕ Fin n) _ _ (absBipartiteGainMatrix K) hcard
    (absBipartiteGainMatrix_nonneg K) (isSymm_absBipartiteGainMatrix K) hconn

end BipartiteLaplacianAndFiedler

/-! ### 2. Descending Fiedler Permutations and Initial `2`-CN Partition -/

section SpectralTwoCnInit

/-- First `m` entries `w_f` of a bipartite Fiedler vector `w : Fin m ⊕ Fin n → ℝ`. -/
def wfVec {m n : ℕ} (w : Fin m ⊕ Fin n → ℝ) : Fin m → ℝ :=
  fun i ↦ w (Sum.inl i)

theorem wfVec_def {m n : ℕ} (w : Fin m ⊕ Fin n → ℝ) :
    wfVec w = fun i ↦ w (Sum.inl i) := rfl

/-- Last `n` entries `w_l` of a bipartite Fiedler vector `w : Fin m ⊕ Fin n → ℝ`. -/
def wlVec {m n : ℕ} (w : Fin m ⊕ Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ w (Sum.inr j)

theorem wlVec_def {m n : ℕ} (w : Fin m ⊕ Fin n → ℝ) :
    wlVec w = fun j ↦ w (Sum.inr j) := rfl

/-- Row permutation sorting `w_f` in descending order. -/
noncomputable def spectralRowPerm {m n : ℕ} (w : Fin m ⊕ Fin n → ℝ) : Equiv.Perm (Fin m) :=
  Tuple.sortDesc (wfVec w)

theorem spectralRowPerm_def {m n : ℕ} (w : Fin m ⊕ Fin n → ℝ) :
    spectralRowPerm w = Tuple.sortDesc (wfVec w) := rfl

/-- Column permutation sorting `w_l` in descending order. -/
noncomputable def spectralColPerm {m n : ℕ} (w : Fin m ⊕ Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sortDesc (wlVec w)

theorem spectralColPerm_def {m n : ℕ} (w : Fin m ⊕ Fin n → ℝ) :
    spectralColPerm w = Tuple.sortDesc (wlVec w) := rfl

/-- Descending monotonicity of `w_f ∘ spectralRowPerm w`. -/
theorem antitone_wfVec_comp_spectralRowPerm {m n : ℕ} (w : Fin m ⊕ Fin n → ℝ) :
    Antitone (wfVec w ∘ spectralRowPerm w) :=
  Tuple.antitone_sortDesc (wfVec w)

/-- Descending monotonicity of `w_l ∘ spectralColPerm w`. -/
theorem antitone_wlVec_comp_spectralColPerm {m n : ℕ} (w : Fin m ⊕ Fin n → ℝ) :
    Antitone (wlVec w ∘ spectralColPerm w) :=
  Tuple.antitone_sortDesc (wlVec w)

/-- Balanced `2`-CN group-size vector `[⌊k / 2⌋, k - ⌊k / 2⌋]`. -/
def balancedSplitSizes (k : ℕ) : Fin 2 → ℕ :=
  ![k / 2, k - k / 2]

theorem balancedSplitSizes_pos {k : ℕ} (hk : 2 ≤ k) (i : Fin 2) :
    1 ≤ balancedSplitSizes k i := by
  fin_cases i <;> simp [balancedSplitSizes] <;> omega

theorem sum_balancedSplitSizes {k : ℕ} :
    ∑ i : Fin 2, balancedSplitSizes k i = k := by
  simp only [Fin.sum_univ_two, balancedSplitSizes, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- Initial balanced `2`-CN topology produced by descending Fiedler spectral sorting. -/
noncomputable def spectralTwoCnInitTopology {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (w : Fin m ⊕ Fin n → ℝ) : CyberTopology n m 2 where
  two_le_ncn := le_rfl
  statePerm := spectralColPerm w
  inputPerm := spectralRowPerm w
  nVec := balancedSplitSizes n
  mVec := balancedSplitSizes m
  nVec_pos := balancedSplitSizes_pos hn
  mVec_pos := balancedSplitSizes_pos hm
  sum_nVec := sum_balancedSplitSizes
  sum_mVec := sum_balancedSplitSizes

end SpectralTwoCnInit

/-! ### 3. Topology Optimization Problem O3 and Exhaustive `2`-CN Partitioning -/

section ProgramO3AndTwoCnSplit

/-- Bandwidth cost evaluated at fixed physical bandwidths `(b_{cp}, b_{cc})` during topology
redesign. -/
def o3BandwidthCost (bp : BandwidthParams) (bcp bcc : ℝ) : ℝ :=
  bandwidthCostFromBandwidths bp bcp bcc

theorem o3BandwidthCost_def (bp : BandwidthParams) (bcp bcc : ℝ) :
    o3BandwidthCost bp bcp bcc = bandwidthCostFromBandwidths bp bcp bcc := rfl

/-- Total round-trip delay `\tau_o(T) = \tau_c(T) + \tau_d(T)` induced by topology `T` for fixed
gain matrix `K` and fixed physical bandwidths `(b_{cp}, b_{cc})`. -/
noncomputable def o3TotalDelay {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (bp : BandwidthParams) (K : Matrix (Fin m) (Fin n) ℝ) (bcp bcc : ℝ) : ℝ :=
  totalDelay (intraDelay T bp K bcc) (interDelay bp K bcp)

theorem o3TotalDelay_def {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (bp : BandwidthParams) (K : Matrix (Fin m) (Fin n) ℝ) (bcp bcc : ℝ) :
    o3TotalDelay T bp K bcp bcc = totalDelay (intraDelay T bp K bcc) (interDelay bp K bcp) :=
  rfl

/-- Delay ratio `c(T) = \tau_d / \tau_o(T)` induced by topology `T` for fixed gain matrix `K`
and bandwidths `(b_{cp}, b_{cc})`. -/
noncomputable def o3DelayRatio {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (bp : BandwidthParams) (K : Matrix (Fin m) (Fin n) ℝ) (bcp bcc : ℝ) : ℝ :=
  interDelay bp K bcp / o3TotalDelay T bp K bcp bcc

theorem o3DelayRatio_def {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (bp : BandwidthParams) (K : Matrix (Fin m) (Fin n) ℝ) (bcp bcc : ℝ) :
    o3DelayRatio T bp K bcp bcc = interDelay bp K bcp / o3TotalDelay T bp K bcp bcc := rfl

/-- Closed-loop `\mathcal{H}_2` objective `J(K, \tau_o(T), c(T))` minimized in the topology
redesign problem for fixed `(K, b_{cp}, b_{cc})`. -/
noncomputable def o3Cost {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn) (bp : BandwidthParams)
    (K : Matrix (Fin m) (Fin n) ℝ) (bcp bcc : ℝ) : ℝ :=
  h2Cost (N := N) wts T K (o3TotalDelay T bp K bcp bcc) (o3DelayRatio T bp K bcp bcc)

theorem o3Cost_def {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn) (bp : BandwidthParams)
    (K : Matrix (Fin m) (Fin n) ℝ) (bcp bcc : ℝ) :
    o3Cost (N := N) wts T bp K bcp bcc =
      h2Cost (N := N) wts T K (o3TotalDelay T bp K bcp bcc) (o3DelayRatio T bp K bcp bcc) := rfl

/-- CN-cost feasibility predicate for the topology redesign problem:
`S_{CN}(T) ≤ S_{CN}(T_{in})`. -/
def o3Feasible {n m ncn N_m : ℕ} (T : CyberTopology n m ncn)
    (T_in : CyberTopology n m N_m) (samples : Fin (CyberTopology.maxNcn m n) → ℝ) : Prop :=
  cnTotalCost T samples ≤ cnTotalCost T_in samples

theorem o3Feasible_def {n m ncn N_m : ℕ} (T : CyberTopology n m ncn)
    (T_in : CyberTopology n m N_m) (samples : Fin (CyberTopology.maxNcn m n) → ℝ) :
    o3Feasible T T_in samples = (cnTotalCost T samples ≤ cnTotalCost T_in samples) := rfl

theorem o3Feasible_self {n m ncn : ℕ} (T_in : CyberTopology n m ncn)
    (samples : Fin (CyberTopology.maxNcn m n) → ℝ) :
    o3Feasible T_in T_in samples :=
  le_rfl

/-- Optimality predicate for a feasible topology `TStar` minimizing `o3Cost` over all feasible
topologies in a candidate class with fixed CN count `ncn`. -/
def isOptimalO3 {N n m r ncn N_m : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (bp : BandwidthParams) (K : Matrix (Fin m) (Fin n) ℝ)
    (bcp bcc : ℝ) (T_in : CyberTopology n m N_m)
    (samples : Fin (CyberTopology.maxNcn m n) → ℝ) (P : CyberTopology n m ncn → Prop)
    (TStar : CyberTopology n m ncn) : Prop :=
  P TStar ∧
    o3Feasible TStar T_in samples ∧
    ∀ T : CyberTopology n m ncn, P T → o3Feasible T T_in samples →
      o3Cost (N := N) wts TStar bp K bcp bcc ≤ o3Cost (N := N) wts T bp K bcp bcc

/-- Parameterization of all valid `2`-CN group-size partitions `[i, m - i]` and `[j, n - j]`
with `1 ≤ i < m` and `1 ≤ j < n`. -/
@[ext]
structure TwoCnSplit (m n : ℕ) where
  /-- First CN input group size `i ∈ [1, m - 1]`. -/
  row1 : ℕ
  /-- First CN state group size `j ∈ [1, n - 1]`. -/
  col1 : ℕ
  /-- Positivity `1 ≤ i`. -/
  row1_pos : 1 ≤ row1
  /-- Upper bound `i < m` ensuring `1 ≤ m - i`. -/
  row1_lt : row1 < m
  /-- Positivity `1 ≤ j`. -/
  col1_pos : 1 ≤ col1
  /-- Upper bound `j < n` ensuring `1 ≤ n - j`. -/
  col1_lt : col1 < n

/-- Equivalence between `TwoCnSplit m n` and the Cartesian product finset
`Finset.Ico 1 m ×ˢ Finset.Ico 1 n`. -/
def twoCnSplitFinsetEquiv (m n : ℕ) :
    TwoCnSplit m n ≃ { p : ℕ × ℕ // p ∈ Finset.Ico 1 m ×ˢ Finset.Ico 1 n } where
  toFun s := ⟨(s.row1, s.col1), Finset.mem_product.mpr
    ⟨Finset.mem_Ico.mpr ⟨s.row1_pos, s.row1_lt⟩,
     Finset.mem_Ico.mpr ⟨s.col1_pos, s.col1_lt⟩⟩⟩
  invFun p :=
    let hp := Finset.mem_product.mp p.2
    { row1 := p.1.1
      col1 := p.1.2
      row1_pos := (Finset.mem_Ico.mp hp.1).1
      row1_lt := (Finset.mem_Ico.mp hp.1).2
      col1_pos := (Finset.mem_Ico.mp hp.2).1
      col1_lt := (Finset.mem_Ico.mp hp.2).2 }
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

noncomputable instance instFintypeTwoCnSplit (m n : ℕ) : Fintype (TwoCnSplit m n) :=
  Fintype.ofEquiv _ (twoCnSplitFinsetEquiv m n).symm

/-- Exact cardinality `(m - 1) * (n - 1)` of `TwoCnSplit m n`. -/
theorem card_twoCnSplit (m n : ℕ) :
    Fintype.card (TwoCnSplit m n) = (m - 1) * (n - 1) := by
  rw [Fintype.card_congr (twoCnSplitFinsetEquiv m n), Fintype.card_coe, Finset.card_product,
    Nat.card_Ico, Nat.card_Ico]

/-- `2`-CN topology induced by fixed permutations `(U, X)` and split `s : TwoCnSplit m n`. -/
def twoCnSplitTopology {m n : ℕ} (s : TwoCnSplit m n) (U : Equiv.Perm (Fin m))
    (X : Equiv.Perm (Fin n)) : CyberTopology n m 2 where
  two_le_ncn := le_rfl
  statePerm := X
  inputPerm := U
  nVec := ![s.col1, n - s.col1]
  mVec := ![s.row1, m - s.row1]
  nVec_pos := fun k ↦ by
    have h1 := s.col1_pos
    have h2 := s.col1_lt
    fin_cases k <;> dsimp <;> omega
  mVec_pos := fun k ↦ by
    have h1 := s.row1_pos
    have h2 := s.row1_lt
    fin_cases k <;> dsimp <;> omega
  sum_nVec := by
    have h2 := s.col1_lt
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  sum_mVec := by
    have h2 := s.row1_lt
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-- Bijection between `TwoCnSplit m n` and the subtype of `2`-CN topologies with fixed
input/state permutations `(U, X)`. -/
def twoCnSplitEquiv {m n : ℕ} (U : Equiv.Perm (Fin m)) (X : Equiv.Perm (Fin n)) :
    TwoCnSplit m n ≃ { T : CyberTopology n m 2 // T.inputPerm = U ∧ T.statePerm = X } where
  toFun s := ⟨twoCnSplitTopology s U X, rfl, rfl⟩
  invFun T :=
    have hm : T.1.mVec 0 + T.1.mVec 1 = m := by simpa [Fin.sum_univ_two] using T.1.sum_mVec
    have hn : T.1.nVec 0 + T.1.nVec 1 = n := by simpa [Fin.sum_univ_two] using T.1.sum_nVec
    have hm1 := T.1.mVec_pos 1
    have hn1 := T.1.nVec_pos 1
    { row1 := T.1.mVec 0
      col1 := T.1.nVec 0
      row1_pos := T.1.mVec_pos 0
      row1_lt := by omega
      col1_pos := T.1.nVec_pos 0
      col1_lt := by omega }
  left_inv _ := rfl
  right_inv T := by
    apply Subtype.ext
    ext1
    · exact T.2.2.symm
    · exact T.2.1.symm
    · have hn : T.1.nVec 0 + T.1.nVec 1 = n := by simpa [Fin.sum_univ_two] using T.1.sum_nVec
      funext k
      fin_cases k
      · rfl
      · dsimp [twoCnSplitTopology]; omega
    · have hm : T.1.mVec 0 + T.1.mVec 1 = m := by simpa [Fin.sum_univ_two] using T.1.sum_mVec
      funext k
      fin_cases k
      · rfl
      · dsimp [twoCnSplitTopology]; omega

/-- Exhaustive minimization over all `(m - 1) × (n - 1)` `2`-CN splits with fixed permutations
`(U, X)`: whenever at least one split satisfies the CN-cost budget, there exists an exact
minimizer of `o3Cost` over all feasible `2`-CN topologies sharing `(U, X)`. -/
theorem exists_optimal_twoCnSplit {N n m r N_m : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (U : Equiv.Perm (Fin m)) (X : Equiv.Perm (Fin n))
    (bp : BandwidthParams) (K : Matrix (Fin m) (Fin n) ℝ) (bcp bcc : ℝ)
    (T_in : CyberTopology n m N_m) (samples : Fin (CyberTopology.maxNcn m n) → ℝ)
    (hfeas : ∃ s : TwoCnSplit m n, o3Feasible (twoCnSplitTopology s U X) T_in samples) :
    ∃ TStar : CyberTopology n m 2,
      isOptimalO3 (N := N) wts bp K bcp bcc T_in samples
        (fun T ↦ T.inputPerm = U ∧ T.statePerm = X) TStar := by
  classical
  let S : Finset (TwoCnSplit m n) :=
    Finset.univ.filter fun s ↦ o3Feasible (twoCnSplitTopology s U X) T_in samples
  obtain ⟨s₀, hs₀⟩ := hfeas
  have hSne : S.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩
  obtain ⟨sStar, hsStar_mem, hsStar_min⟩ := Finset.exists_min_image S
    (fun s ↦ o3Cost (N := N) wts (twoCnSplitTopology s U X) bp K bcp bcc) hSne
  have hsStar_feas : o3Feasible (twoCnSplitTopology sStar U X) T_in samples :=
    (Finset.mem_filter.mp hsStar_mem).2
  refine ⟨twoCnSplitTopology sStar U X, ⟨rfl, rfl⟩, hsStar_feas, fun T hperm hTfeas ↦ ?_⟩
  let s : TwoCnSplit m n := (twoCnSplitEquiv U X).symm ⟨T, hperm⟩
  have hTs : twoCnSplitTopology s U X = T :=
    congrArg Subtype.val ((twoCnSplitEquiv U X).apply_symm_apply ⟨T, hperm⟩)
  have hs_mem : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hTs] using hTfeas⟩
  simpa [hTs] using hsStar_min s hs_mem

end ProgramO3AndTwoCnSplit

/-! ### 4. Multi-CN Recursive Refinement and Global Selection Over `[2, N_m]` -/

section MultiCnRefinement

/-- Group-size vector obtained by splitting entry `q` into `part1` and `sz q - part1`. -/
def splitGroupVec {ncn : ℕ} (sz : Fin ncn → ℕ) (q : Fin ncn) (part1 : ℕ)
    (i : Fin (ncn + 1)) : ℕ :=
  if h : i.val < ncn then
    let j : Fin ncn := ⟨i.val, h⟩
    if j = q then part1 else sz j
  else sz q - part1

/-- Positivity of every entry in `splitGroupVec sz q part1` when `1 ≤ part1 < sz q`. -/
theorem splitGroupVec_pos {ncn : ℕ} {sz : Fin ncn → ℕ}
    (hpos : ∀ j : Fin ncn, 1 ≤ sz j) (q : Fin ncn) {part1 : ℕ}
    (hp1 : 1 ≤ part1) (hp2 : part1 < sz q) (i : Fin (ncn + 1)) :
    1 ≤ splitGroupVec sz q part1 i := by
  dsimp only [splitGroupVec]
  split_ifs with hlt heq
  · exact hp1
  · exact hpos _
  · omega

/-- Total-size conservation `∑ splitGroupVec sz q part1 = ∑ sz`. -/
theorem sum_splitGroupVec {ncn total : ℕ} {sz : Fin ncn → ℕ}
    (hsum : ∑ j : Fin ncn, sz j = total) (q : Fin ncn) {part1 : ℕ}
    (hp2 : part1 < sz q) :
    ∑ i : Fin (ncn + 1), splitGroupVec sz q part1 i = total := by
  rw [Fin.sum_univ_castSucc]
  have hlast : splitGroupVec sz q part1 (Fin.last ncn) = sz q - part1 := by
    simp [splitGroupVec]
  have hcast : ∀ j : Fin ncn,
      splitGroupVec sz q part1 j.castSucc = if j = q then part1 else sz j := fun j ↦ by
    dsimp only [splitGroupVec]
    have hj : j.castSucc.val < ncn := j.isLt
    simp only [hj, ↓reduceDIte]
    rfl
  rw [hlast]
  simp_rw [hcast]
  have hsplit : ∑ j : Fin ncn, (if j = q then part1 else sz j) =
      part1 + ∑ j ∈ Finset.univ.erase q, sz j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q)]
    simp only [↓reduceIte, add_right_inj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [(Finset.mem_erase.mp hj).1]
  have htot : sz q + ∑ j ∈ Finset.univ.erase q, sz j = total := by
    rw [Finset.add_sum_erase Finset.univ sz (Finset.mem_univ q)]
    exact hsum
  rw [hsplit]
  omega

/-- Subdivide a diagonal CN block `q` having `2 ≤ mVec q` and `2 ≤ nVec q` into two CNs with
sizes `(mA, nA)` and `(mVec q - mA, nVec q - nA)` while preserving `inputPerm` and `statePerm`.
-/
def splitDiagonalCnBlock {n m ncn : ℕ} (T : CyberTopology n m ncn) (q : Fin ncn)
    (mA nA : ℕ) (hm1 : 1 ≤ mA) (hm2 : mA < T.mVec q) (hn1 : 1 ≤ nA) (hn2 : nA < T.nVec q) :
    CyberTopology n m (ncn + 1) where
  two_le_ncn := le_trans T.two_le_ncn (Nat.le_succ ncn)
  statePerm := T.statePerm
  inputPerm := T.inputPerm
  nVec := splitGroupVec T.nVec q nA
  mVec := splitGroupVec T.mVec q mA
  nVec_pos := splitGroupVec_pos T.nVec_pos q hn1 hn2
  mVec_pos := splitGroupVec_pos T.mVec_pos q hm1 hm2
  sum_nVec := sum_splitGroupVec T.sum_nVec q hn2
  sum_mVec := sum_splitGroupVec T.sum_mVec q hm2

/-- Subdivide an off-diagonal pair of CN blocks `(q₁, q₂)` when row block `q₁` has `2 ≤ mVec q₁`
and column block `q₂` has `2 ≤ nVec q₂`, splitting `q₁` in rows and `q₂` in columns into
`(mVec q₁ - mA, nVec q₂ - nA)` as the new CN while preserving `inputPerm` and `statePerm`. -/
def splitCrossCnBlock {n m ncn : ℕ} (T : CyberTopology n m ncn) (q₁ q₂ : Fin ncn)
    (mA nA : ℕ) (hm1 : 1 ≤ mA) (hm2 : mA < T.mVec q₁) (hn1 : 1 ≤ nA) (hn2 : nA < T.nVec q₂) :
    CyberTopology n m (ncn + 1) where
  two_le_ncn := le_trans T.two_le_ncn (Nat.le_succ ncn)
  statePerm := T.statePerm
  inputPerm := T.inputPerm
  nVec := splitGroupVec T.nVec q₂ nA
  mVec := splitGroupVec T.mVec q₁ mA
  nVec_pos := splitGroupVec_pos T.nVec_pos q₂ hn1 hn2
  mVec_pos := splitGroupVec_pos T.mVec_pos q₁ hm1 hm2
  sum_nVec := sum_splitGroupVec T.sum_nVec q₂ hn2
  sum_mVec := sum_splitGroupVec T.sum_mVec q₁ hm2

private theorem exists_two_le_of_sum_gt {ncn total : ℕ} {sz : Fin ncn → ℕ}
    (hsum : ∑ j : Fin ncn, sz j = total) (hlt : ncn < total) :
    ∃ q : Fin ncn, 2 ≤ sz q := by
  by_contra hnone
  push Not at hnone
  have hle : ∑ j : Fin ncn, sz j ≤ ncn := by
    calc ∑ j : Fin ncn, sz j ≤ ∑ _j : Fin ncn, 1 :=
          Finset.sum_le_sum fun j _ ↦ by have := hnone j; omega
      _ = ncn := by simp
  omega

/-- Single-step pigeonhole refinement theorem: whenever `ncn < min m n`, any valid `ncn`-CN
topology `T` can be refined to a valid `(ncn + 1)`-CN topology `T'` preserving `(inputPerm,
statePerm)` by either splitting a diagonal block `(q, q)` or, if all diagonal blocks have row or
column size `1`, splitting an off-diagonal pair `(q₁, q₂)` with `q₁ ≠ q₂`. -/
theorem exists_cn_refinement {n m ncn : ℕ} (T : CyberTopology n m ncn) (hlt : ncn < min m n) :
    ∃ T' : CyberTopology n m (ncn + 1),
      T'.inputPerm = T.inputPerm ∧ T'.statePerm = T.statePerm := by
  have hm_lt : ncn < m := lt_of_lt_of_le hlt (min_le_left _ _)
  have hn_lt : ncn < n := lt_of_lt_of_le hlt (min_le_right _ _)
  obtain ⟨q₁, hq₁⟩ := exists_two_le_of_sum_gt T.sum_mVec hm_lt
  obtain ⟨q₂, hq₂⟩ := exists_two_le_of_sum_gt T.sum_nVec hn_lt
  by_cases hdiag : ∃ q : Fin ncn, 2 ≤ T.mVec q ∧ 2 ≤ T.nVec q
  · obtain ⟨q, hqm, hqn⟩ := hdiag
    exact ⟨splitDiagonalCnBlock T q (T.mVec q / 2) (T.nVec q / 2)
      (by omega) (by omega) (by omega) (by omega), rfl, rfl⟩
  · exact ⟨splitCrossCnBlock T q₁ q₂ (T.mVec q₁ / 2) (T.nVec q₂ / 2)
      (by omega) (by omega) (by omega) (by omega), rfl, rfl⟩

/-- Global selection over any finite family of candidate topologies spanning CN counts in
`[2, N_m]` that includes the initial topology `T_in`: selects an optimal `(N*, T*)` satisfying
the CN-cost constraint and minimizing `o3Cost` over all feasible candidates. -/
theorem exists_optimal_o3_over_ncn {N n m r N_m k : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (bp : BandwidthParams) (K : Matrix (Fin m) (Fin n) ℝ)
    (bcp bcc : ℝ) (T_in : CyberTopology n m N_m)
    (samples : Fin (CyberTopology.maxNcn m n) → ℝ)
    (candidates : Fin k → Σ ncn : ℕ, CyberTopology n m ncn)
    (hin : ∃ i₀ : Fin k, candidates i₀ = ⟨N_m, T_in⟩) :
    ∃ iStar : Fin k,
      let NStar := (candidates iStar).1
      let TStar := (candidates iStar).2
      2 ≤ NStar ∧
      NStar ≤ CyberTopology.maxNcn m n ∧
      o3Feasible TStar T_in samples ∧
      o3Cost (N := N) wts TStar bp K bcp bcc ≤ o3Cost (N := N) wts T_in bp K bcp bcc ∧
      ∀ i : Fin k, o3Feasible (candidates i).2 T_in samples →
        o3Cost (N := N) wts TStar bp K bcp bcc ≤
          o3Cost (N := N) wts (candidates i).2 bp K bcp bcc := by
  classical
  let S : Finset (Fin k) :=
    Finset.univ.filter fun i ↦ o3Feasible (candidates i).2 T_in samples
  obtain ⟨i₀, hi₀⟩ := hin
  have hi₀_feas : o3Feasible (candidates i₀).2 T_in samples := by
    rw [hi₀]
    exact o3Feasible_self T_in samples
  have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_feas⟩⟩
  obtain ⟨iStar, hiStar_mem, hiStar_min⟩ := Finset.exists_min_image S
    (fun i ↦ o3Cost (N := N) wts (candidates i).2 bp K bcp bcc) hSne
  have hiStar_feas : o3Feasible (candidates iStar).2 T_in samples :=
    (Finset.mem_filter.mp hiStar_mem).2
  have hi₀_mem : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_feas⟩
  have hle_in : o3Cost (N := N) wts (candidates iStar).2 bp K bcp bcc ≤
      o3Cost (N := N) wts T_in bp K bcp bcc := by
    have h1 := hiStar_min i₀ hi₀_mem
    rw [hi₀] at h1
    exact h1
  refine ⟨iStar, (candidates iStar).2.two_le_ncn, ?_, hiStar_feas, hle_in, fun i hi_feas ↦ ?_⟩
  · rw [CyberTopology.maxNcn_def]
    exact (candidates iStar).2.ncn_le_min
  · exact hiStar_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_feas⟩)

end MultiCnRefinement

end Papers.arxiv_2102_02403

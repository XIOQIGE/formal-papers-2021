module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Silun Zhang, Thomas Ohlson Timoudas,
and Munther Dahleh, "Network Consensus with Privacy: A Secret Sharing Method",
arXiv:2103.03432 (v1), https://arxiv.org/abs/2103.03432.
Original paper copyright (c) 2021 Silun Zhang, Thomas Ohlson Timoudas, Munther Dahleh,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03432.HandshakeSelection
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Channel Laplacians, Block Operators, and Consensus Contraction Rate

Formalizes per-channel edge weights, per-channel Laplacian matrices, doubly-stochastic update
matrices, matching-Laplacian quadratic identities, channel-Laplacian expectations, the stacked
block-diagonal channel Laplacian, Kronecker nullspace identities, and the algebraic-connectivity
consensus contraction factor from Silun Zhang, Thomas Ohlson Timoudas, and Munther Dahleh,
*Network Consensus with Privacy: A Secret Sharing Method* (`arXiv:2103.03432v1`), under standard
Lean axioms.

## Main declarations

- `channelEdgeWeight`, `channelLapMatrix`, `one_sub_smul_channelLapMatrix_nonneg`,
  `one_sub_smul_channelLapMatrix_mulVec_one`, `one_vecMul_one_sub_smul_channelLapMatrix`,
  `one_sub_smul_channelLapMatrix_mem_doublyStochastic`,
  `channelLapMatrix_not_mem_doublyStochastic_completeGraph_two`: channel Laplacian, doubly
  stochastic property of $I_N - \gamma L^k(t)$, and $K_2$ counterexample refuting double
  stochasticity of $L^k(t)$ itself.
- `channelLapMatrix_sq_of_ne_of_channel_eq`, `channelLapMatrix_sq_of_ne_of_not_channel_eq`,
  `channelLapMatrix_sq_diag_of_exists_channel_eq`,
  `channelLapMatrix_sq_diag_of_not_exists_channel_eq`,
  `channelLapMatrix_sq_of_isProperEdgeColoring`,
  `dotProduct_one_sub_smul_channelLapMatrix_mulVec`: matching-Laplacian identities $(L^k(t))^2 =
  2 L^k(t)$.
- `expectation_channelEdgeWeight`, `expectation_channelLapMatrix`,
  `expectation_channelLapMatrix_matrix`, `expectation_channelLapMatrix_sq`,
  `expectation_channelLapMatrix_sq_matrix`,
  `expectation_dotProduct_one_sub_smul_channelLapMatrix_mulVec`: expectations of $L^k(t)$ and
  $(L^k(t))^2$.
- `blockChannelLapMatrix`, `kronecker_one_transpose_mul_blockChannelLapMatrix`,
  `kroneckerVec_one_vecMul_blockChannelLapMatrix`, `blockChannelLapMatrix_mulVec_kronecker_one`,
  `blockChannelLapMatrix_mul_kronecker_one`: block-diagonal $\overline{L}(t)$ and Kronecker
  annihilation identities.
- `consensusContractionFactor`, `algebraicConnectivity_le_two_mul_maxDegree`,
  `one_le_maxDegree_of_connected`, `dotProduct_one_sub_lapMatrix_le_consensusContractionFactor`,
  `exists_unit_zero_sum_eq_consensusContractionFactor`,
  `consensusContractionFactor_mem_Ico`, `consensusContractionFactor_ge_maxDegree_ratio`,
  `expectation_sum_sq_one_sub_smul_blockChannelLapMatrix_mulVec`,
  `expectation_sum_sq_one_sub_smul_blockChannelLapMatrix_le`: Fiedler/Gershgorin contraction rate
  $\overline{c}$ and stacked Lyapunov expectation bound.

## Source correspondence

- Section IV.C (`privacy.tex`, line 780) and Section V.A (lines 915–984): eq. (15),
  doubly-stochastic update matrix $I_N - \gamma L^k(t)$ (line 921), and Lemma 8 (eqs. (16a)–(16b)).
- Section V.A (lines 997–1016): eq. (18) and eqs. (19a)–(19b).
- Section V.A (lines 1064–1097) and Section V.B (line 1326): eq. (23), Courant–Fischer Rayleigh
  maximum (lines 1081–1085), eq. (24), Gershgorin bound
  (`algebraicConnectivity_le_two_mul_maxDegree`, `one_le_maxDegree_of_connected`), and interval
  bounds on $\overline{c}$ (lines 1093–1097).

## Formalization notes

In `arXiv:2103.03432v1`, Section V.A (`privacy.tex`, line 921) states that $L^k(t)$ defined in
eq. (15) is doubly stochastic for all $k \in [M]$ and $t \in \mathbb{N}$.
This does not hold as written: $L^k(t)$ has zero row and column sums (`channelLapMatrix_mulVec_one`)
and entry $-1$ on channel-$k$ edges (witnessed on $K_2$ by
`channelLapMatrix_not_mem_doublyStochastic_completeGraph_two`). Instead, for any proper
edge-channel coloring and $\gamma \in [0, 1]$, the per-channel step matrix $I_N - \gamma L^k(t)$ is
doubly stochastic (`one_sub_smul_channelLapMatrix_mem_doublyStochastic`).
-/

public section

namespace Papers.arxiv_2103_03432

open Finset Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped Kronecker

section ChannelLapMatrix
variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {M : ℕ}

/-- Indicator weight of edge `(i, j)` on channel `k` under an edge labeling `c`. -/
def channelEdgeWeight (c : G.EdgeLabeling (Fin M)) (k : Fin M) (i j : V) : ℝ :=
  if h : G.Adj i j then (if c ⟨s(i, j), h⟩ = k then 1 else 0) else 0
theorem channelEdgeWeight_def (c : G.EdgeLabeling (Fin M)) : channelEdgeWeight G c = fun k i j ↦
    if h : G.Adj i j then (if c ⟨s(i, j), h⟩ = k then 1 else 0) else 0 := by rfl
@[simp, grind =] theorem channelEdgeWeight_self (c : G.EdgeLabeling (Fin M)) (k : Fin M) (i : V) :
    channelEdgeWeight G c k i i = 0 := by simp [channelEdgeWeight]
/-- Symmetry of `channelEdgeWeight G c k` in the vertex arguments `i` and `j`. -/
theorem channelEdgeWeight_comm (c : G.EdgeLabeling (Fin M)) (k : Fin M) (i j : V) :
    channelEdgeWeight G c k i j = channelEdgeWeight G c k j i := by
  by_cases h : G.Adj i j
  · have hsym : (⟨s(i, j), h⟩ : G.edgeSet) = ⟨s(j, i), h.symm⟩ := Subtype.ext Sym2.eq_swap
    simp [channelEdgeWeight, h, h.symm, hsym]
  · have h' : ¬G.Adj j i := fun hji ↦ h hji.symm
    simp [channelEdgeWeight, h, h']
/-- Explicit value of `channelEdgeWeight` when `G.Adj i j` holds. -/
theorem channelEdgeWeight_of_adj (c : G.EdgeLabeling (Fin M)) (k : Fin M) {i j : V}
    (h : G.Adj i j) :
    channelEdgeWeight G c k i j = if c ⟨s(i, j), h⟩ = k then 1 else 0 := by
  simp [channelEdgeWeight, h]
/-- `channelEdgeWeight` vanishes on non-adjacent vertex pairs. -/
theorem channelEdgeWeight_of_not_adj (c : G.EdgeLabeling (Fin M)) (k : Fin M) {i j : V}
    (h : ¬G.Adj i j) : channelEdgeWeight G c k i j = 0 := by simp [channelEdgeWeight, h]
/-- Nonnegativity of `channelEdgeWeight`. -/
theorem channelEdgeWeight_nonneg (c : G.EdgeLabeling (Fin M)) (k : Fin M) (i j : V) :
    0 ≤ channelEdgeWeight G c k i j := by rw [channelEdgeWeight]; split_ifs <;> norm_num
/-- Upper bound `channelEdgeWeight ≤ 1`. -/
theorem channelEdgeWeight_le_one (c : G.EdgeLabeling (Fin M)) (k : Fin M) (i j : V) :
    channelEdgeWeight G c k i j ≤ 1 := by rw [channelEdgeWeight]; split_ifs <;> norm_num
@[simp] theorem channelEdgeWeight_sq (c : G.EdgeLabeling (Fin M)) (k : Fin M) (i j : V) :
    (channelEdgeWeight G c k i j) ^ 2 = channelEdgeWeight G c k i j := by
  rw [channelEdgeWeight]; split_ifs <;> norm_num
@[simp] theorem channelEdgeWeight_mul_self (c : G.EdgeLabeling (Fin M)) (k : Fin M) (i j : V) :
    channelEdgeWeight G c k i j * channelEdgeWeight G c k i j = channelEdgeWeight G c k i j := by
  rw [← sq, channelEdgeWeight_sq]
/-- Summing `channelEdgeWeight G c k i j` across all channels yields the adjacency indicator. -/
theorem sum_channelEdgeWeight (c : G.EdgeLabeling (Fin M)) (i j : V) :
    (∑ k : Fin M, channelEdgeWeight G c k i j) = if G.Adj i j then 1 else 0 := by
  by_cases h : G.Adj i j <;> simp [channelEdgeWeight, h]
/-- Sum of `channelEdgeWeight G c k i ℓ` over `G.neighborFinset i` equals the sum over `V`. -/
theorem sum_neighborFinset_channelEdgeWeight_eq_sum_univ [Fintype V]
    (c : G.EdgeLabeling (Fin M)) (k : Fin M) (i : V) :
    (∑ ℓ ∈ G.neighborFinset i, channelEdgeWeight G c k i ℓ) =
      ∑ ℓ : V, channelEdgeWeight G c k i ℓ := by
  classical
  refine Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hnot ↦ ?_
  rw [mem_neighborFinset] at hnot
  exact channelEdgeWeight_of_not_adj G c k hnot

variable [Fintype V] [DecidableEq V]

/-- Per-channel Laplacian matrix associated with channel `k` under an edge labeling `c`. -/
def channelLapMatrix (c : G.EdgeLabeling (Fin M)) (k : Fin M) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then ∑ ℓ ∈ G.neighborFinset i, channelEdgeWeight G c k i ℓ
    else -channelEdgeWeight G c k i j
theorem channelLapMatrix_def (c : G.EdgeLabeling (Fin M)) (k : Fin M) :
    channelLapMatrix G c k = Matrix.of fun i j ↦
      if i = j then ∑ ℓ ∈ G.neighborFinset i, channelEdgeWeight G c k i ℓ
      else -channelEdgeWeight G c k i j := by rfl
@[simp, grind =] theorem channelLapMatrix_apply (c : G.EdgeLabeling (Fin M)) (k : Fin M)
    (i j : V) : channelLapMatrix G c k i j =
      if i = j then ∑ ℓ ∈ G.neighborFinset i, channelEdgeWeight G c k i ℓ
      else -channelEdgeWeight G c k i j := by rfl
/-- Diagonal entry `(i, i)` of `channelLapMatrix G c k`. -/
theorem channelLapMatrix_diag (c : G.EdgeLabeling (Fin M)) (k : Fin M) (i : V) :
    channelLapMatrix G c k i i = ∑ ℓ ∈ G.neighborFinset i, channelEdgeWeight G c k i ℓ := by simp
/-- Off-diagonal entry `(i, j)` of `channelLapMatrix G c k` for `i ≠ j`. -/
theorem channelLapMatrix_offDiag (c : G.EdgeLabeling (Fin M)) (k : Fin M) {i j : V}
    (hij : i ≠ j) : channelLapMatrix G c k i j = -channelEdgeWeight G c k i j := by simp [hij]
/-- Rewrites the neighbor sum of `channelEdgeWeight` as a sum over `Finset.univ.erase i`. -/
theorem sum_neighborFinset_channelEdgeWeight_eq_sum_erase
    (c : G.EdgeLabeling (Fin M)) (k : Fin M) (i : V) :
    (∑ ℓ ∈ G.neighborFinset i, channelEdgeWeight G c k i ℓ) =
      ∑ ℓ ∈ Finset.univ.erase i, channelEdgeWeight G c k i ℓ := by
  rw [sum_neighborFinset_channelEdgeWeight_eq_sum_univ,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), channelEdgeWeight_self, zero_add]
/-- Symmetry of `channelLapMatrix G c k`. -/
theorem isSymm_channelLapMatrix (c : G.EdgeLabeling (Fin M)) (k : Fin M) :
    (channelLapMatrix G c k).IsSymm := by
  ext i j
  rw [transpose_apply, channelLapMatrix_apply, channelLapMatrix_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij, channelEdgeWeight_comm]
@[simp] theorem transpose_channelLapMatrix (c : G.EdgeLabeling (Fin M)) (k : Fin M) :
    (channelLapMatrix G c k)ᵀ = channelLapMatrix G c k :=
  isSymm_channelLapMatrix G c k
@[simp] theorem channelLapMatrix_mulVec_one (c : G.EdgeLabeling (Fin M)) (k : Fin M) :
    (channelLapMatrix G c k).mulVec 1 = 0 := by
  ext i
  rw [mulVec, dotProduct, Pi.zero_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Pi.one_apply, mul_one, channelLapMatrix_diag]
  have hoff : (∑ x ∈ Finset.univ.erase i, channelLapMatrix G c k i x) =
        -∑ x ∈ Finset.univ.erase i, channelEdgeWeight G c k i x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx ↦
      channelLapMatrix_offDiag G c k (Finset.ne_of_mem_erase hx).symm
  rw [hoff, ← sum_neighborFinset_channelEdgeWeight_eq_sum_erase, add_neg_cancel]
@[simp] theorem one_vecMul_channelLapMatrix (c : G.EdgeLabeling (Fin M)) (k : Fin M) :
    (1 : V → ℝ) ᵥ* channelLapMatrix G c k = 0 := by
  rw [← mulVec_transpose, transpose_channelLapMatrix, channelLapMatrix_mulVec_one]
@[simp] theorem one_sub_smul_channelLapMatrix_mulVec_one
    (c : G.EdgeLabeling (Fin M)) (k : Fin M) (γ : ℝ) :
    (1 - γ • channelLapMatrix G c k) *ᵥ 1 = 1 := by
  rw [sub_mulVec, one_mulVec, smul_mulVec, channelLapMatrix_mulVec_one, smul_zero, sub_zero]
@[simp] theorem one_vecMul_one_sub_smul_channelLapMatrix
    (c : G.EdgeLabeling (Fin M)) (k : Fin M) (γ : ℝ) :
    (1 : V → ℝ) ᵥ* (1 - γ • channelLapMatrix G c k) = 1 := by
  rw [← mulVec_transpose, transpose_sub, transpose_one, transpose_smul,
    transpose_channelLapMatrix, one_sub_smul_channelLapMatrix_mulVec_one]
/-- Each row sum of `1 - γ • channelLapMatrix G c k` equals `1`. -/
theorem sum_row_one_sub_smul_channelLapMatrix
    (c : G.EdgeLabeling (Fin M)) (k : Fin M) (γ : ℝ) (i : V) :
    (∑ j : V, (1 - γ • channelLapMatrix G c k) i j) = 1 := by
  simpa [mulVec, dotProduct] using congrFun (one_sub_smul_channelLapMatrix_mulVec_one G c k γ) i
/-- Each column sum of `1 - γ • channelLapMatrix G c k` equals `1`. -/
theorem sum_col_one_sub_smul_channelLapMatrix
    (c : G.EdgeLabeling (Fin M)) (k : Fin M) (γ : ℝ) (j : V) :
    (∑ i : V, (1 - γ • channelLapMatrix G c k) i j) = 1 := by
  simpa [vecMul, dotProduct] using congrFun (one_vecMul_one_sub_smul_channelLapMatrix G c k γ) j
/-- Summing `channelLapMatrix G c k` over all channels `k` recovers `G.lapMatrix ℝ`. -/
theorem sum_channelLapMatrix (c : G.EdgeLabeling (Fin M)) :
    (∑ k : Fin M, channelLapMatrix G c k) = G.lapMatrix ℝ := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    simp only [channelLapMatrix_diag, lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply_eq,
      adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte, sub_zero]
    rw [Finset.sum_comm]
    simp_rw [sum_channelEdgeWeight]
    have hsum : (∑ x ∈ G.neighborFinset i, if G.Adj i x then (1 : ℝ) else 0) =
          ∑ _x ∈ G.neighborFinset i, (1 : ℝ) :=
      Finset.sum_congr rfl fun x hx ↦ ite_eq_left ((G.mem_neighborFinset i x).1 hx)
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, ← G.card_neighborFinset_eq_degree]
  · simp only [channelLapMatrix_offDiag G _ _ hij, Finset.sum_neg_distrib,
      sum_channelEdgeWeight, lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply_ne _ hij,
      adjMatrix_apply, zero_sub]
end ChannelLapMatrix

section ProperChannelLapMatrix
variable {V : Type*} {G : SimpleGraph V} {M : ℕ} {c : G.EdgeLabeling (Fin M)}

/-- Under a proper edge coloring `c`, at most one neighbor `j` of `i` shares edge channel `k`. -/
theorem eq_of_adj_of_channel_eq (hc : G.IsProperEdgeColoring c) {k : Fin M} {i j₁ j₂ : V}
    (h₁ : G.Adj i j₁) (h₂ : G.Adj i j₂)
    (hc₁ : c ⟨s(i, j₁), h₁⟩ = k) (hc₂ : c ⟨s(i, j₂), h₂⟩ = k) : j₁ = j₂ :=
  isProperEdgeColoring_iff_forall_adj.1 hc i j₁ j₂ h₁ h₂ (hc₁.trans hc₂.symm)

variable [DecidableRel G.Adj]

/-- Under a proper edge coloring, `channelEdgeWeight G c k i` vanishes on at least one of any
two distinct vertices `j₁ ≠ j₂`. -/
theorem channelEdgeWeight_mul_channelEdgeWeight_of_ne (hc : G.IsProperEdgeColoring c)
    (k : Fin M) (i : V) {j₁ j₂ : V} (hne : j₁ ≠ j₂) :
    channelEdgeWeight G c k i j₁ * channelEdgeWeight G c k i j₂ = 0 := by
  simp only [channelEdgeWeight]
  split_ifs with h₁ hc₁ h₂ hc₂
  · exact False.elim (hne (eq_of_adj_of_channel_eq hc h₁ h₂ hc₁ hc₂))
  all_goals ring

variable [Fintype V]

/-- Under a proper edge coloring, the incident channel-`k` edge-weight sum at `i` is `0` or `1`. -/
theorem sum_channelEdgeWeight_of_isProperEdgeColoring (hc : G.IsProperEdgeColoring c)
    (k : Fin M) (i : V) :
    (∑ ℓ ∈ G.neighborFinset i, channelEdgeWeight G c k i ℓ) =
      if ∃ ℓ : V, ∃ h : G.Adj i ℓ, c ⟨s(i, ℓ), h⟩ = k then 1 else 0 := by
  classical
  split_ifs with hex
  · rcases hex with ⟨ℓ₀, h₀, hc₀⟩
    rw [Finset.sum_eq_single ℓ₀]
    · simp [channelEdgeWeight, h₀, hc₀]
    · intro ℓ hℓ hne
      have hadj : G.Adj i ℓ := (G.mem_neighborFinset i ℓ).1 hℓ
      have hne_col : c ⟨s(i, ℓ), hadj⟩ ≠ k :=
        fun hcol ↦ hne (eq_of_adj_of_channel_eq hc hadj h₀ hcol hc₀)
      simp [channelEdgeWeight, hadj, hne_col]
    · intro hnot; exact False.elim (hnot ((G.mem_neighborFinset i ℓ₀).2 h₀))
  · refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    have hadj : G.Adj i ℓ := (G.mem_neighborFinset i ℓ).1 hℓ
    have hne_col : c ⟨s(i, ℓ), hadj⟩ ≠ k := fun hcol ↦ hex ⟨ℓ, hadj, hcol⟩
    simp [channelEdgeWeight, hadj, hne_col]

variable [DecidableEq V]

/-- Entrywise nonnegativity of `1 - γ • channelLapMatrix G c k` for proper `c` and
`0 ≤ γ ≤ 1`. -/
theorem one_sub_smul_channelLapMatrix_nonneg (hc : G.IsProperEdgeColoring c)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (k : Fin M) (i j : V) :
    0 ≤ (1 - γ • channelLapMatrix G c k) i j := by
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
      channelLapMatrix_diag, sum_channelEdgeWeight_of_isProperEdgeColoring hc k i]
    split_ifs <;> linarith
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, smul_eq_mul,
      channelLapMatrix_offDiag G c k hij, mul_neg, sub_neg_eq_add, zero_add]
    exact mul_nonneg hγ₀ (channelEdgeWeight_nonneg G c k i j)

/-- Equation (15) (Section V.A, `privacy.tex:915–921`, repaired): for any proper edge-channel
coloring `c` and `0 ≤ γ ≤ 1`, the per-channel step matrix `1 - γ • channelLapMatrix G c k` belongs
to `doublyStochastic ℝ V`. -/
theorem one_sub_smul_channelLapMatrix_mem_doublyStochastic (hc : G.IsProperEdgeColoring c)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (k : Fin M) :
    1 - γ • channelLapMatrix G c k ∈ doublyStochastic ℝ V := by
  rw [mem_doublyStochastic]
  exact ⟨one_sub_smul_channelLapMatrix_nonneg hc hγ₀ hγ₁ k,
    one_sub_smul_channelLapMatrix_mulVec_one G c k γ,
    one_vecMul_one_sub_smul_channelLapMatrix G c k γ⟩

/-- Counterexample on $K_2$ with a single channel (Section V.A, eq. (15), `privacy.tex:921`)
showing that `channelLapMatrix` itself is not doubly stochastic (in particular, its row sums are `0`
and its off-diagonal entry is `-1`). -/
theorem channelLapMatrix_not_mem_doublyStochastic_completeGraph_two :
    let G : SimpleGraph (Fin 2) := ⊤
    let c : G.EdgeLabeling (Fin 1) := fun _ ↦ 0
    G.IsProperEdgeColoring c ∧
      channelLapMatrix G c 0 ∉ doublyStochastic ℝ (Fin 2) := by
  intro G c
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rw [isProperEdgeColoring_iff_forall_adj]
    intro i j₁ j₂ h₁ h₂ _
    have hn₁ : i ≠ j₁ := G.ne_of_adj h₁
    have hn₂ : i ≠ j₂ := G.ne_of_adj h₂
    fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  · have hrow : (channelLapMatrix G c 0 *ᵥ 1) 0 = 1 :=
      congrFun (mulVec_one_of_mem_doublyStochastic hmem) 0
    have hzero : (channelLapMatrix G c 0 *ᵥ 1) 0 = 0 := by
      rw [channelLapMatrix_mulVec_one]; rfl
    linarith

private lemma channelLapMatrix_sq_offDiag_formula (hc : G.IsProperEdgeColoring c)
    (k : Fin M) {i j : V} (hij : i ≠ j) :
    ((channelLapMatrix G c k) ^ 2) i j =
      (channelLapMatrix G c k i i + channelLapMatrix G c k j j) *
        channelLapMatrix G c k i j := by
  rw [sq, Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _
      (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : (∑ x ∈ (Finset.univ.erase i).erase j,
        channelLapMatrix G c k i x * channelLapMatrix G c k x j) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxj : x ≠ j := (Finset.mem_erase.1 hx).1
    have hxi : x ≠ i := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hx)).1
    rw [channelLapMatrix_offDiag G c k hxi.symm, channelLapMatrix_offDiag G c k hxj,
      neg_mul_neg, channelEdgeWeight_comm G c k i x]
    exact channelEdgeWeight_mul_channelEdgeWeight_of_ne hc k x hij
  rw [hrest, add_zero]; ring

private lemma channelLapMatrix_sq_diag_formula (c : G.EdgeLabeling (Fin M)) (k : Fin M) (i : V) :
    ((channelLapMatrix G c k) ^ 2) i i =
      (channelLapMatrix G c k i i) ^ 2 + channelLapMatrix G c k i i := by
  rw [sq, Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : (∑ x ∈ Finset.univ.erase i,
        channelLapMatrix G c k i x * channelLapMatrix G c k x i) =
      channelLapMatrix G c k i i := by
    rw [channelLapMatrix_diag, sum_neighborFinset_channelEdgeWeight_eq_sum_erase]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxi : x ≠ i := (Finset.mem_erase.1 hx).1
    rw [channelLapMatrix_offDiag G c k hxi.symm, channelLapMatrix_offDiag G c k hxi,
      neg_mul_neg, channelEdgeWeight_comm G c k x i, channelEdgeWeight_mul_self]
  rw [hrest, sq]

/-- Off-diagonal entry `(i, j)` of `(channelLapMatrix G c k) ^ 2` when channel `k` appears on
edge `(i, j)`. -/
theorem channelLapMatrix_sq_of_ne_of_channel_eq (hc : G.IsProperEdgeColoring c)
    (k : Fin M) {i j : V} (hij : i ≠ j) (h : ∃ h : G.Adj i j, c ⟨s(i, j), h⟩ = k) :
    ((channelLapMatrix G c k) ^ 2) i j = -2 := by
  rcases h with ⟨hadj, hcol⟩
  rw [channelLapMatrix_sq_offDiag_formula hc k hij]
  have hii : channelLapMatrix G c k i i = 1 := by
    rw [channelLapMatrix_diag, sum_channelEdgeWeight_of_isProperEdgeColoring hc k i,
      ite_eq_left ⟨j, hadj, hcol⟩]
  have hjj : channelLapMatrix G c k j j = 1 := by
    have hsym : (⟨s(j, i), hadj.symm⟩ : G.edgeSet) = ⟨s(i, j), hadj⟩ := Subtype.ext Sym2.eq_swap
    rw [channelLapMatrix_diag, sum_channelEdgeWeight_of_isProperEdgeColoring hc k j,
      ite_eq_left ⟨i, hadj.symm, by rw [hsym, hcol]⟩]
  have hij_val : channelLapMatrix G c k i j = -1 := by
    rw [channelLapMatrix_offDiag G c k hij, channelEdgeWeight_of_adj G c k hadj, ite_eq_left hcol]
  rw [hii, hjj, hij_val]; ring

/-- Off-diagonal entry `(i, j)` of `(channelLapMatrix G c k) ^ 2` vanishes when channel `k` is
absent on `(i, j)`. -/
theorem channelLapMatrix_sq_of_ne_of_not_channel_eq (hc : G.IsProperEdgeColoring c)
    (k : Fin M) {i j : V} (hij : i ≠ j) (h : ¬∃ h : G.Adj i j, c ⟨s(i, j), h⟩ = k) :
    ((channelLapMatrix G c k) ^ 2) i j = 0 := by
  rw [channelLapMatrix_sq_offDiag_formula hc k hij]
  have hij_val : channelLapMatrix G c k i j = 0 := by
    rw [channelLapMatrix_offDiag G c k hij, channelEdgeWeight]
    split_ifs with hadj hcol
    · exact False.elim (h ⟨hadj, hcol⟩)
    all_goals ring
  rw [hij_val, mul_zero]

/-- Diagonal entry `(i, i)` of `(channelLapMatrix G c k) ^ 2` equals `2` when `i` has an incident
edge on channel `k`. -/
theorem channelLapMatrix_sq_diag_of_exists_channel_eq (hc : G.IsProperEdgeColoring c)
    (k : Fin M) (i : V) (h : ∃ ℓ : V, ∃ h : G.Adj i ℓ, c ⟨s(i, ℓ), h⟩ = k) :
    ((channelLapMatrix G c k) ^ 2) i i = 2 := by
  rw [channelLapMatrix_sq_diag_formula c k i, channelLapMatrix_diag,
    sum_channelEdgeWeight_of_isProperEdgeColoring hc k i, ite_eq_left h]; ring

/-- Diagonal entry `(i, i)` of `(channelLapMatrix G c k) ^ 2` vanishes when `i` has no incident
edge on channel `k`. -/
theorem channelLapMatrix_sq_diag_of_not_exists_channel_eq (hc : G.IsProperEdgeColoring c)
    (k : Fin M) (i : V) (h : ¬∃ ℓ : V, ∃ h : G.Adj i ℓ, c ⟨s(i, ℓ), h⟩ = k) :
    ((channelLapMatrix G c k) ^ 2) i i = 0 := by
  rw [channelLapMatrix_sq_diag_formula c k i, channelLapMatrix_diag,
    sum_channelEdgeWeight_of_isProperEdgeColoring hc k i, ite_eq_right h]; ring

/-- Matching-Laplacian identity `(L^k)^2 = 2 • L^k` for any proper edge coloring `c`. -/
theorem channelLapMatrix_sq_of_isProperEdgeColoring (hc : G.IsProperEdgeColoring c) (k : Fin M) :
    (channelLapMatrix G c k) ^ 2 = (2 : ℝ) • channelLapMatrix G c k := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    by_cases hex : ∃ ℓ : V, ∃ h : G.Adj i ℓ, c ⟨s(i, ℓ), h⟩ = k
    · rw [channelLapMatrix_sq_diag_of_exists_channel_eq hc k i hex, channelLapMatrix_diag,
        sum_channelEdgeWeight_of_isProperEdgeColoring hc k i, ite_eq_left hex, mul_one]
    · rw [channelLapMatrix_sq_diag_of_not_exists_channel_eq hc k i hex, channelLapMatrix_diag,
        sum_channelEdgeWeight_of_isProperEdgeColoring hc k i, ite_eq_right hex, mul_zero]
  · by_cases hex : ∃ h : G.Adj i j, c ⟨s(i, j), h⟩ = k
    · rcases hex with ⟨hadj, hcol⟩
      rw [channelLapMatrix_sq_of_ne_of_channel_eq hc k hij ⟨hadj, hcol⟩,
        channelLapMatrix_offDiag G c k hij, channelEdgeWeight_of_adj G c k hadj, ite_eq_left hcol]
      ring
    · rw [channelLapMatrix_sq_of_ne_of_not_channel_eq hc k hij hex,
        channelLapMatrix_offDiag G c k hij, channelEdgeWeight]
      split_ifs with hadj hcol
      · exact False.elim (hex ⟨hadj, hcol⟩)
      all_goals ring

/-- Multiplicative matching-Laplacian identity `L^k * L^k = 2 • L^k` for any proper coloring
`c`. -/
theorem channelLapMatrix_mul_self_of_isProperEdgeColoring
    (hc : G.IsProperEdgeColoring c) (k : Fin M) :
    channelLapMatrix G c k * channelLapMatrix G c k = (2 : ℝ) • channelLapMatrix G c k := by
  rw [← sq, channelLapMatrix_sq_of_isProperEdgeColoring hc k]

/-- Closed form `(I - γ L^k)ᵀ (I - γ L^k) = I - 2 (γ - γ^2) L^k` under a proper edge coloring. -/
theorem transpose_one_sub_smul_channelLapMatrix_mul_self
    (hc : G.IsProperEdgeColoring c) (k : Fin M) (γ : ℝ) :
    (1 - γ • channelLapMatrix G c k)ᵀ * (1 - γ • channelLapMatrix G c k) =
      1 - (2 * (γ - γ ^ 2)) • channelLapMatrix G c k := by
  rw [transpose_sub, transpose_one, transpose_smul, transpose_channelLapMatrix,
    sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
    channelLapMatrix_mul_self_of_isProperEdgeColoring hc k, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Quadratic form identity for `(1 - γ • channelLapMatrix G c k) *ᵥ z` under a proper edge
coloring. -/
theorem dotProduct_one_sub_smul_channelLapMatrix_mulVec
    (hc : G.IsProperEdgeColoring c) (k : Fin M) (γ : ℝ) (z : V → ℝ) :
    dotProduct ((1 - γ • channelLapMatrix G c k).mulVec z)
      ((1 - γ • channelLapMatrix G c k).mulVec z) =
      dotProduct z ((1 - (2 * (γ - γ ^ 2)) • channelLapMatrix G c k).mulVec z) := by
  let A : Matrix V V ℝ := 1 - γ • channelLapMatrix G c k
  have hA : Aᵀ = A := by
    simp [A, transpose_sub, transpose_one, transpose_smul, transpose_channelLapMatrix]
  calc
    (A *ᵥ z) ⬝ᵥ (A *ᵥ z) = ((A *ᵥ z) ᵥ* A) ⬝ᵥ z := dotProduct_mulVec (A *ᵥ z) A z
    _ = ((A *ᵥ z) ᵥ* Aᵀ) ⬝ᵥ z := by rw [hA]
    _ = (A *ᵥ (A *ᵥ z)) ⬝ᵥ z := by rw [vecMul_transpose]
    _ = ((Aᵀ * A) *ᵥ z) ⬝ᵥ z := by rw [mulVec_mulVec, hA]
    _ = z ⬝ᵥ ((Aᵀ * A) *ᵥ z) := dotProduct_comm _ _
    _ = z ⬝ᵥ ((1 - (2 * (γ - γ ^ 2)) • channelLapMatrix G c k) *ᵥ z) := by
      rw [transpose_one_sub_smul_channelLapMatrix_mul_self hc k γ]
end ProperChannelLapMatrix

section ChannelLapMatrixExpectation
variable {V : Type*} {G : SimpleGraph V} {M : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Ω → G.EdgeLabeling (Fin M)}

private lemma integrable_edge_indicator (h_unif : ∀ (e : G.edgeSet) (k : Fin M),
      (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 1 / (M : ℝ))
    (e : G.edgeSet) (k : Fin M) :
    Integrable (fun ω ↦ if c ω e = k then (1 : ℝ) else 0) μ := by
  by_contra hni
  have h0 : (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 0 := integral_undef hni
  rw [h_unif e k] at h0
  exact one_div_ne_zero (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 k.pos)) h0

variable [DecidableRel G.Adj]

private lemma integrable_channelEdgeWeight (h_unif : ∀ (e : G.edgeSet) (k : Fin M),
      (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 1 / (M : ℝ))
    (k : Fin M) (i j : V) :
    Integrable (fun ω ↦ channelEdgeWeight G (c ω) k i j) μ := by
  by_cases h : G.Adj i j
  · simp only [channelEdgeWeight_of_adj G _ k h]
    exact integrable_edge_indicator h_unif ⟨s(i, j), h⟩ k
  · simp only [channelEdgeWeight_of_not_adj G _ k h]; exact integrable_zero _ _ _

/-- Expectation of `channelEdgeWeight` under uniform `1 / M` single-edge channel marginals. -/
theorem expectation_channelEdgeWeight (h_unif : ∀ (e : G.edgeSet) (k : Fin M),
      (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 1 / (M : ℝ))
    (k : Fin M) (i j : V) :
    (∫ ω, channelEdgeWeight G (c ω) k i j ∂μ) = if G.Adj i j then 1 / (M : ℝ) else 0 := by
  by_cases h : G.Adj i j
  · simp only [channelEdgeWeight_of_adj G _ k h, ite_eq_left h]; exact h_unif ⟨s(i, j), h⟩ k
  · simp [channelEdgeWeight_of_not_adj G _ k h, h]

variable [Fintype V] [DecidableEq V]

private lemma integrable_channelLapMatrix_apply (h_unif : ∀ (e : G.edgeSet) (k : Fin M),
      (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 1 / (M : ℝ))
    (k : Fin M) (i j : V) :
    Integrable (fun ω ↦ channelLapMatrix G (c ω) k i j) μ := by
  by_cases hij : i = j
  · subst hij; simp only [channelLapMatrix_diag]
    exact integrable_finsetSum _ fun ℓ _ ↦ integrable_channelEdgeWeight h_unif k i ℓ
  · simp only [channelLapMatrix_offDiag G _ k hij]
    exact (integrable_channelEdgeWeight h_unif k i j).neg

/-- Lemma 8 (Section V.A, eq. (16a), `privacy.tex:926–935`): entrywise expectation
`∫ ω, channelLapMatrix G (c ω) k i j ∂μ = ((1 / M) • L) i j`. -/
theorem expectation_channelLapMatrix (h_unif : ∀ (e : G.edgeSet) (k : Fin M),
      (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 1 / (M : ℝ))
    (k : Fin M) (i j : V) :
    (∫ ω, channelLapMatrix G (c ω) k i j ∂μ) = ((1 / (M : ℝ)) • G.lapMatrix ℝ) i j := by
  by_cases hij : i = j
  · subst hij
    simp only [channelLapMatrix_diag, Matrix.smul_apply, lapMatrix, Matrix.sub_apply, degMatrix,
      diagonal_apply_eq, adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte, sub_zero, smul_eq_mul]
    rw [integral_finsetSum _ (fun ℓ _ ↦ integrable_channelEdgeWeight h_unif k i ℓ)]
    simp_rw [expectation_channelEdgeWeight h_unif k i]
    have hsum : (∑ x ∈ G.neighborFinset i, if G.Adj i x then 1 / (M : ℝ) else 0) =
          ∑ _x ∈ G.neighborFinset i, 1 / (M : ℝ) :=
      Finset.sum_congr rfl fun x hx ↦ ite_eq_left ((G.mem_neighborFinset i x).1 hx)
    rw [hsum, Finset.sum_const, nsmul_eq_mul, ← SimpleGraph.card_neighborFinset_eq_degree,
      mul_comm]
  · simp only [channelLapMatrix_offDiag G _ k hij, integral_neg,
      expectation_channelEdgeWeight h_unif k i j, Matrix.smul_apply, lapMatrix, Matrix.sub_apply,
      degMatrix, diagonal_apply_ne _ hij, adjMatrix_apply, zero_sub, smul_eq_mul]
    split_ifs <;> ring

/-- Lemma 8 (Section V.A, eq. (16a), `privacy.tex:926–935`): matrix expectation identity
`𝔼[L^k] = (1 / M) • L`. -/
theorem expectation_channelLapMatrix_matrix (h_unif : ∀ (e : G.edgeSet) (k : Fin M),
      (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 1 / (M : ℝ))
    (k : Fin M) :
    Matrix.of (fun i j ↦ ∫ ω, channelLapMatrix G (c ω) k i j ∂μ) =
      (1 / (M : ℝ)) • G.lapMatrix ℝ := by ext i j; exact expectation_channelLapMatrix h_unif k i j

/-- Lemma 8 (Section V.A, eq. (16b), `privacy.tex:926–935`): entrywise second-moment expectation
`∫ ω, ((L^k)^2) i j ∂μ = ((2 / M) • L) i j` for proper random edge colorings with uniform
`1 / M` marginals. -/
theorem expectation_channelLapMatrix_sq (h_proper : ∀ ω, G.IsProperEdgeColoring (c ω))
    (h_unif : ∀ (e : G.edgeSet) (k : Fin M),
      (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 1 / (M : ℝ))
    (k : Fin M) (i j : V) :
    (∫ ω, ((channelLapMatrix G (c ω) k) ^ 2) i j ∂μ) = ((2 / (M : ℝ)) • G.lapMatrix ℝ) i j := by
  have hsq : (fun ω ↦ ((channelLapMatrix G (c ω) k) ^ 2) i j) =
        fun ω ↦ 2 * channelLapMatrix G (c ω) k i j := by
    ext ω
    rw [channelLapMatrix_sq_of_isProperEdgeColoring (h_proper ω) k,
      Matrix.smul_apply, smul_eq_mul]
  rw [hsq, integral_const_mul, expectation_channelLapMatrix h_unif k i j]
  simp only [Matrix.smul_apply, smul_eq_mul]; ring

/-- Lemma 8 (Section V.A, eq. (16b), `privacy.tex:926–935`): matrix second-moment expectation
identity `𝔼[(L^k)^2] = (2 / M) • L`. -/
theorem expectation_channelLapMatrix_sq_matrix (h_proper : ∀ ω, G.IsProperEdgeColoring (c ω))
    (h_unif : ∀ (e : G.edgeSet) (k : Fin M),
      (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 1 / (M : ℝ))
    (k : Fin M) :
    Matrix.of (fun i j ↦ ∫ ω, ((channelLapMatrix G (c ω) k) ^ 2) i j ∂μ) =
      (2 / (M : ℝ)) • G.lapMatrix ℝ := by
  ext i j; exact expectation_channelLapMatrix_sq h_proper h_unif k i j

/-- Integrability of the squared norm `‖(1 - γ • channelLapMatrix G (c ω) k) *ᵥ z‖^2`. -/
theorem integrable_dotProduct_one_sub_smul_channelLapMatrix_mulVec [IsProbabilityMeasure μ]
    (h_proper : ∀ ω, G.IsProperEdgeColoring (c ω))
    (h_unif : ∀ (e : G.edgeSet) (k : Fin M),
      (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 1 / (M : ℝ))
    (k : Fin M) (γ : ℝ) (z : V → ℝ) :
    Integrable (fun ω ↦ dotProduct ((1 - γ • channelLapMatrix G (c ω) k).mulVec z)
      ((1 - γ • channelLapMatrix G (c ω) k).mulVec z)) μ := by
  have hpt : (fun ω ↦ dotProduct ((1 - γ • channelLapMatrix G (c ω) k).mulVec z)
        ((1 - γ • channelLapMatrix G (c ω) k).mulVec z)) =
      fun ω ↦ ∑ i : V, ∑ j : V,
        z i * (((1 : Matrix V V ℝ) i j -
          2 * (γ - γ ^ 2) * channelLapMatrix G (c ω) k i j) * z j) := by
    ext ω
    rw [dotProduct_one_sub_smul_channelLapMatrix_mulVec (h_proper ω) k γ z]
    simp only [dotProduct, mulVec, Finset.mul_sum, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
  rw [hpt]
  refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have h1 : Integrable (fun _ : Ω ↦ (1 : Matrix V V ℝ) i j) μ := integrable_const _
  have h2 : Integrable (fun ω : Ω ↦ 2 * (γ - γ ^ 2) * channelLapMatrix G (c ω) k i j) μ :=
    (integrable_channelLapMatrix_apply h_unif k i j).const_mul _
  exact ((h1.sub h2).mul_const (z j)).const_mul (z i)

/-- Expected squared norm `𝔼[‖(1 - γ • L^k) z‖^2] = z ⬝ᵥ (I - (2 / M)(γ - γ^2) L) z`. -/
theorem expectation_dotProduct_one_sub_smul_channelLapMatrix_mulVec [IsProbabilityMeasure μ]
    (h_proper : ∀ ω, G.IsProperEdgeColoring (c ω))
    (h_unif : ∀ (e : G.edgeSet) (k : Fin M),
      (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 1 / (M : ℝ))
    (k : Fin M) (γ : ℝ) (z : V → ℝ) :
    (∫ ω, dotProduct ((1 - γ • channelLapMatrix G (c ω) k).mulVec z)
        ((1 - γ • channelLapMatrix G (c ω) k).mulVec z) ∂μ) =
      dotProduct z ((1 - ((2 / (M : ℝ)) * (γ - γ ^ 2)) • G.lapMatrix ℝ).mulVec z) := by
  have hpt : (fun ω ↦ dotProduct ((1 - γ • channelLapMatrix G (c ω) k).mulVec z)
        ((1 - γ • channelLapMatrix G (c ω) k).mulVec z)) =
      fun ω ↦ ∑ i : V, ∑ j : V,
        z i * (((1 : Matrix V V ℝ) i j -
          2 * (γ - γ ^ 2) * channelLapMatrix G (c ω) k i j) * z j) := by
    ext ω
    rw [dotProduct_one_sub_smul_channelLapMatrix_mulVec (h_proper ω) k γ z]
    simp only [dotProduct, mulVec, Finset.mul_sum, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
  rw [hpt]
  have hint_ij : ∀ i j : V, Integrable (fun ω ↦
        z i * (((1 : Matrix V V ℝ) i j -
          2 * (γ - γ ^ 2) * channelLapMatrix G (c ω) k i j) * z j)) μ := by
    intro i j
    have h1 : Integrable (fun _ : Ω ↦ (1 : Matrix V V ℝ) i j) μ := integrable_const _
    have h2 : Integrable (fun ω : Ω ↦ 2 * (γ - γ ^ 2) * channelLapMatrix G (c ω) k i j) μ :=
      (integrable_channelLapMatrix_apply h_unif k i j).const_mul _
    exact ((h1.sub h2).mul_const (z j)).const_mul (z i)
  rw [integral_finsetSum Finset.univ (fun i _ ↦
    integrable_finsetSum Finset.univ (fun j _ ↦ hint_ij i j))]
  simp only [dotProduct, mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun j _ ↦ hint_ij i j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : (∫ ω, z i * (((1 : Matrix V V ℝ) i j -
          2 * (γ - γ ^ 2) * channelLapMatrix G (c ω) k i j) * z j) ∂μ) =
        z i * (((1 : Matrix V V ℝ) i j -
          2 * (γ - γ ^ 2) * (∫ ω, channelLapMatrix G (c ω) k i j ∂μ)) * z j) := by
    rw [integral_const_mul, integral_mul_const,
      integral_sub (integrable_const _)
        ((integrable_channelLapMatrix_apply h_unif k i j).const_mul _),
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
      integral_const_mul]
  rw [hexp, expectation_channelLapMatrix h_unif k i j]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring
end ChannelLapMatrixExpectation

section BlockChannelLapMatrix
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {M : ℕ}

/-- Block-diagonal channel Laplacian matrix across all `M` channels. -/
def blockChannelLapMatrix (c : G.EdgeLabeling (Fin M)) : Matrix (Fin M × V) (Fin M × V) ℝ :=
  Matrix.of fun ki₁ ki₂ ↦ if ki₁.1 = ki₂.1 then channelLapMatrix G c ki₁.1 ki₁.2 ki₂.2 else 0
theorem blockChannelLapMatrix_def (c : G.EdgeLabeling (Fin M)) :
    blockChannelLapMatrix G c = Matrix.of fun ki₁ ki₂ ↦
      if ki₁.1 = ki₂.1 then channelLapMatrix G c ki₁.1 ki₁.2 ki₂.2 else 0 := by rfl
@[simp, grind =] theorem blockChannelLapMatrix_apply (c : G.EdgeLabeling (Fin M))
    (ki₁ ki₂ : Fin M × V) : blockChannelLapMatrix G c ki₁ ki₂ =
      if ki₁.1 = ki₂.1 then channelLapMatrix G c ki₁.1 ki₁.2 ki₂.2 else 0 := by rfl
/-- Symmetry of `blockChannelLapMatrix G c`. -/
theorem isSymm_blockChannelLapMatrix (c : G.EdgeLabeling (Fin M)) :
    (blockChannelLapMatrix G c).IsSymm := by
  ext ⟨k₁, i⟩ ⟨k₂, j⟩
  rw [transpose_apply, blockChannelLapMatrix_apply, blockChannelLapMatrix_apply]
  by_cases hk : k₁ = k₂
  · subst hk; simp only [↓reduceIte]; exact (isSymm_channelLapMatrix G c k₁).apply i j
  · simp [hk, Ne.symm hk]
@[simp] theorem transpose_blockChannelLapMatrix (c : G.EdgeLabeling (Fin M)) :
    (blockChannelLapMatrix G c)ᵀ = blockChannelLapMatrix G c :=
  isSymm_blockChannelLapMatrix G c
@[simp] theorem blockChannelLapMatrix_mulVec_apply (c : G.EdgeLabeling (Fin M))
    (z : Fin M × V → ℝ) (k : Fin M) (i : V) : (blockChannelLapMatrix G c *ᵥ z) (k, i) =
      (channelLapMatrix G c k *ᵥ (fun j ↦ z (k, j))) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, blockChannelLapMatrix_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hne; simp [Ne.symm hne]
  · exact fun h ↦ False.elim (h (Finset.mem_univ k))
@[simp] theorem one_sub_smul_blockChannelLapMatrix_mulVec_apply (c : G.EdgeLabeling (Fin M))
    (γ : ℝ) (z : Fin M × V → ℝ) (k : Fin M) (i : V) :
    ((1 - γ • blockChannelLapMatrix G c) *ᵥ z) (k, i) =
      ((1 - γ • channelLapMatrix G c k) *ᵥ (fun j ↦ z (k, j))) i := by
  simp [sub_mulVec, smul_mulVec]
/-- Left Kronecker annihilation `(A ⊗ 1_Vᵀ) * blockChannelLapMatrix G c = 0`. -/
theorem kronecker_one_transpose_mul_blockChannelLapMatrix {ι : Type*}
    (c : G.EdgeLabeling (Fin M)) (A : Matrix ι (Fin M) ℝ) :
    (A ⊗ₖ Matrix.of (fun (_ : Fin 1) (_ : V) ↦ (1 : ℝ))) * blockChannelLapMatrix G c = 0 := by
  ext ⟨u, r⟩ ⟨k₂, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, of_apply, mul_one,
    blockChannelLapMatrix_apply, Matrix.zero_apply]
  rw [Finset.sum_eq_single k₂]
  · simp only [↓reduceIte, ← Finset.mul_sum]
    have hcol : (∑ i : V, channelLapMatrix G c k₂ i j) = 0 := by
      simpa [vecMul, dotProduct] using congrFun (one_vecMul_channelLapMatrix G c k₂) j
    rw [hcol, mul_zero]
  · intro k' _ hne; simp [hne]
  · exact fun h ↦ False.elim (h (Finset.mem_univ k₂))
/-- Left multiplication of `blockChannelLapMatrix G c` by a channel-constant vector
`fun ki ↦ v ki.1` vanishes. -/
theorem kroneckerVec_one_vecMul_blockChannelLapMatrix (c : G.EdgeLabeling (Fin M))
    (v : Fin M → ℝ) :
    (fun ki : Fin M × V ↦ v ki.1) ᵥ* blockChannelLapMatrix G c = 0 := by
  ext ⟨k₂, j⟩; simp only [vecMul, dotProduct, Fintype.sum_prod_type, blockChannelLapMatrix_apply,
    Pi.zero_apply]
  rw [Finset.sum_eq_single k₂]
  · simp only [↓reduceIte, ← Finset.mul_sum]
    have hcol : (∑ i : V, channelLapMatrix G c k₂ i j) = 0 := by
      simpa [vecMul, dotProduct] using congrFun (one_vecMul_channelLapMatrix G c k₂) j
    rw [hcol, mul_zero]
  · intro k' _ hne; simp [hne]
  · exact fun h ↦ False.elim (h (Finset.mem_univ k₂))
/-- Right multiplication of `blockChannelLapMatrix G c` by a channel-constant vector
`fun ki ↦ v ki.1` vanishes. -/
theorem blockChannelLapMatrix_mulVec_kronecker_one (c : G.EdgeLabeling (Fin M)) (v : Fin M → ℝ) :
    blockChannelLapMatrix G c *ᵥ (fun ki : Fin M × V ↦ v ki.1) = 0 := by
  rw [← vecMul_transpose, transpose_blockChannelLapMatrix,
    kroneckerVec_one_vecMul_blockChannelLapMatrix]
/-- Right Kronecker annihilation `blockChannelLapMatrix G c * (B ⊗ 1_V) = 0`. -/
theorem blockChannelLapMatrix_mul_kronecker_one {ι : Type*} (c : G.EdgeLabeling (Fin M))
    (B : Matrix (Fin M) ι ℝ) :
    blockChannelLapMatrix G c * (B ⊗ₖ Matrix.of (fun (_ : V) (_ : Fin 1) ↦ (1 : ℝ))) = 0 := by
  ext ⟨k₁, i⟩ ⟨u, r⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, of_apply, mul_one,
    blockChannelLapMatrix_apply, Matrix.zero_apply]
  rw [Finset.sum_eq_single k₁]
  · simp only [↓reduceIte, ← Finset.sum_mul]
    have hrow : (∑ j : V, channelLapMatrix G c k₁ i j) = 0 := by
      simpa [mulVec, dotProduct] using congrFun (channelLapMatrix_mulVec_one G c k₁) i
    rw [hrow, zero_mul]
  · intro k' _ hne; simp [Ne.symm hne]
  · exact fun h ↦ False.elim (h (Finset.mem_univ k₁))
end BlockChannelLapMatrix

section ConsensusContractionFactor
variable {V : Type*} [Fintype V]

/-- Mean-square contraction factor `1 - (2 / M) * (γ - γ ^ 2) * G.algebraicConnectivity` on the
zero-sum disagreement subspace. -/
noncomputable def consensusContractionFactor (G : SimpleGraph V) (M : ℕ) (γ : ℝ) : ℝ :=
  1 - (2 / (M : ℝ)) * (γ - γ ^ 2) * G.algebraicConnectivity
theorem consensusContractionFactor_def (G : SimpleGraph V) (M : ℕ) (γ : ℝ) :
    consensusContractionFactor G M γ =
      1 - (2 / (M : ℝ)) * (γ - γ ^ 2) * G.algebraicConnectivity := by rfl

/-- Gershgorin upper bound `G.algebraicConnectivity ≤ 2 * G.maxDegree` on nontrivial finite
graphs. -/
theorem algebraicConnectivity_le_two_mul_maxDegree [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.algebraicConnectivity ≤ 2 * (G.maxDegree : ℝ) :=
  (G.algebraicConnectivity_le_maxLapEigenvalue).trans
    (G.maxLapEigenvalue_le_two_mul_of_forall_degree_le G.degree_le_maxDegree)

/-- Any nontrivial connected finite graph has maximum degree at least `1`. -/
theorem one_le_maxDegree_of_connected [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) : 1 ≤ G.maxDegree := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hG u v
  cases p with
  | nil => exact False.elim (huv rfl)
  | @cons _ w _ hadj _ =>
    have hpos : 0 < (G.neighborFinset u).card :=
      Finset.card_pos.2 ⟨w, (G.mem_neighborFinset u w).2 hadj⟩
    have hle : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
    rw [← G.card_neighborFinset_eq_degree] at hle; omega

/-- Rayleigh contraction bound for `1 - ((2 / M) * (γ - γ^2)) • G.lapMatrix ℝ` on zero-sum
vectors. -/
theorem dotProduct_one_sub_lapMatrix_le_consensusContractionFactor [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : ℕ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {z : V → ℝ} (hz : ∑ i : V, z i = 0) :
    dotProduct z ((1 - ((2 / (M : ℝ)) * (γ - γ ^ 2)) • G.lapMatrix ℝ).mulVec z) ≤
      consensusContractionFactor G M γ * dotProduct z z := by
  have hcoef : 0 ≤ (2 / (M : ℝ)) * (γ - γ ^ 2) := mul_nonneg (by positivity) (by nlinarith)
  have hmul := mul_le_mul_of_nonneg_left (G.lapMatrix_rayleigh_sandwich hz).1 hcoef
  rw [sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    consensusContractionFactor_def]
  linarith

/-- Attainability of `consensusContractionFactor G M γ` by a unit zero-sum Fiedler
eigenvector. -/
theorem exists_unit_zero_sum_eq_consensusContractionFactor [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : ℕ) (γ : ℝ) :
    ∃ u : V → ℝ, (∑ i : V, u i ^ 2) = 1 ∧ (∑ i : V, u i) = 0 ∧
      dotProduct u ((1 - ((2 / (M : ℝ)) * (γ - γ ^ 2)) • G.lapMatrix ℝ).mulVec u) =
        consensusContractionFactor G M γ := by
  obtain ⟨u, hu1, hu0, heig⟩ := G.exists_unit_eigenvector_algebraicConnectivity
  refine ⟨u, hu1, hu0, ?_⟩
  have hdot : dotProduct u u = 1 := by simpa [dotProduct, sq] using hu1
  rw [sub_mulVec, one_mulVec, smul_mulVec, heig, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, hdot, consensusContractionFactor_def]
  ring

/-- Connected nontrivial graphs satisfy `0 < G.algebraicConnectivity ≤ 2 * G.maxDegree`. -/
theorem algebraicConnectivity_mem_Ioc_of_connected [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    0 < G.algebraicConnectivity ∧ G.algebraicConnectivity ≤ 2 * (G.maxDegree : ℝ) :=
  ⟨G.algebraicConnectivity_pos_iff_connected.2 hG, algebraicConnectivity_le_two_mul_maxDegree G⟩

/-- Contraction interval `1 - λ₂ / (2 M) ≤ consensusContractionFactor G M γ < 1` for `1 ≤ M`
and `0 < γ < 1`. -/
theorem consensusContractionFactor_mem_Ico [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {M : ℕ} (hM₁ : 1 ≤ M) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    1 - G.algebraicConnectivity / (2 * (M : ℝ)) ≤ consensusContractionFactor G M γ ∧
      consensusContractionFactor G M γ < 1 := by
  have hlam : 0 < G.algebraicConnectivity := G.algebraicConnectivity_pos_iff_connected.2 hG
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM₁
  rw [consensusContractionFactor_def]
  refine ⟨?_, ?_⟩
  · have hdiff : (1 - (2 / (M : ℝ)) * (γ - γ ^ 2) * G.algebraicConnectivity) -
        (1 - G.algebraicConnectivity / (2 * (M : ℝ))) =
          (2 / (M : ℝ)) * G.algebraicConnectivity * (γ - 1 / 2) ^ 2 := by field_simp; ring
    have hnn : 0 ≤ (2 / (M : ℝ)) * G.algebraicConnectivity * (γ - 1 / 2) ^ 2 := by positivity
    linarith
  · have hpos : 0 < (2 / (M : ℝ)) * (γ - γ ^ 2) * G.algebraicConnectivity :=
      mul_pos (mul_pos (div_pos zero_lt_two hMpos) (by nlinarith)) hlam
    linarith

/-- Lower bound `(d_max - 1) / (2 d_max - 1) ≤ consensusContractionFactor G M γ` and `[0, 1)`
membership under `2 * G.maxDegree ≤ M + 1` and `0 < γ < 1`. -/
theorem consensusContractionFactor_ge_maxDegree_ratio [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {M : ℕ} (hM : 2 * G.maxDegree ≤ M + 1)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ((G.maxDegree : ℝ) - 1) / (2 * (G.maxDegree : ℝ) - 1) ≤ consensusContractionFactor G M γ ∧
      0 ≤ consensusContractionFactor G M γ ∧ consensusContractionFactor G M γ < 1 := by
  have hd₁ : 1 ≤ G.maxDegree := one_le_maxDegree_of_connected hG
  have hM₁ : 1 ≤ M := by omega
  have hd_cast : (1 : ℝ) ≤ (G.maxDegree : ℝ) := Nat.one_le_cast.2 hd₁
  have hM_cast : 2 * (G.maxDegree : ℝ) - 1 ≤ (M : ℝ) := by
    have h2 : (2 : ℝ) * (G.maxDegree : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hM
    linarith
  have hIco := consensusContractionFactor_mem_Ico hG hM₁ hγ₀ hγ₁
  have hgersh : G.algebraicConnectivity ≤ 2 * (G.maxDegree : ℝ) :=
    algebraicConnectivity_le_two_mul_maxDegree G
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM₁
  have h2d_pos : (0 : ℝ) < 2 * (G.maxDegree : ℝ) - 1 := by linarith
  have h2d_ne : 2 * (G.maxDegree : ℝ) - 1 ≠ 0 := h2d_pos.ne'
  have hfrac1 : G.algebraicConnectivity / (2 * (M : ℝ)) ≤ (G.maxDegree : ℝ) / (M : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hMpos]; nlinarith
  have hfrac2 : (G.maxDegree : ℝ) / (M : ℝ) ≤
      (G.maxDegree : ℝ) / (2 * (G.maxDegree : ℝ) - 1) :=
    div_le_div_of_nonneg_left (by positivity) h2d_pos hM_cast
  have hident : 1 - (G.maxDegree : ℝ) / (2 * (G.maxDegree : ℝ) - 1) =
      ((G.maxDegree : ℝ) - 1) / (2 * (G.maxDegree : ℝ) - 1) := by
    rw [one_sub_div h2d_ne]; congr 1; ring
  have hlow : ((G.maxDegree : ℝ) - 1) / (2 * (G.maxDegree : ℝ) - 1) ≤
      consensusContractionFactor G M γ := by linarith [hIco.1]
  have hratio_nn : 0 ≤ ((G.maxDegree : ℝ) - 1) / (2 * (G.maxDegree : ℝ) - 1) :=
    div_nonneg (by linarith) h2d_pos.le
  exact ⟨hlow, hratio_nn.trans hlow, hIco.2⟩

/-- Expected squared norm of `(1 - γ • blockChannelLapMatrix G (c ω)) *ᵥ z` expressed via
the graph Laplacian quadratic form across channels. -/
theorem expectation_sum_sq_one_sub_smul_blockChannelLapMatrix_mulVec [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : Ω → G.EdgeLabeling (Fin M)} (h_proper : ∀ ω, G.IsProperEdgeColoring (c ω))
    (h_unif : ∀ (e : G.edgeSet) (k : Fin M),
      (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 1 / (M : ℝ))
    (γ : ℝ) (z : Fin M × V → ℝ) :
    (∫ ω, (∑ ki : Fin M × V, (((1 - γ • blockChannelLapMatrix G (c ω)) *ᵥ z) ki) ^ 2) ∂μ) =
      ∑ k : Fin M, dotProduct (fun i ↦ z (k, i))
        ((1 - ((2 / (M : ℝ)) * (γ - γ ^ 2)) • G.lapMatrix ℝ).mulVec (fun i ↦ z (k, i))) := by
  have hpt : (fun ω ↦ ∑ ki : Fin M × V,
        (((1 - γ • blockChannelLapMatrix G (c ω)) *ᵥ z) ki) ^ 2) =
      fun ω ↦ ∑ k : Fin M, dotProduct
        ((1 - γ • channelLapMatrix G (c ω) k).mulVec (fun i ↦ z (k, i)))
        ((1 - γ • channelLapMatrix G (c ω) k).mulVec (fun i ↦ z (k, i))) := by
    ext ω; simp [Fintype.sum_prod_type, dotProduct, sq]
  rw [hpt, integral_finsetSum Finset.univ fun k _ ↦
    integrable_dotProduct_one_sub_smul_channelLapMatrix_mulVec h_proper h_unif k γ _]
  exact Finset.sum_congr rfl fun k _ ↦
    expectation_dotProduct_one_sub_smul_channelLapMatrix_mulVec h_proper h_unif k γ _

/-- Contraction inequality `𝔼[‖(1 - γ • blockChannelLapMatrix G (c ω)) *ᵥ z‖^2] ≤
consensusContractionFactor G M γ * ‖z‖^2` for channel-wise zero-sum vectors `z`. -/
theorem expectation_sum_sq_one_sub_smul_blockChannelLapMatrix_le [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : Ω → G.EdgeLabeling (Fin M)} (h_proper : ∀ ω, G.IsProperEdgeColoring (c ω))
    (h_unif : ∀ (e : G.edgeSet) (k : Fin M),
      (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 1 / (M : ℝ))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {z : Fin M × V → ℝ} (hz : ∀ k : Fin M, ∑ i : V, z (k, i) = 0) :
    (∫ ω, (∑ ki : Fin M × V, (((1 - γ • blockChannelLapMatrix G (c ω)) *ᵥ z) ki) ^ 2) ∂μ) ≤
      consensusContractionFactor G M γ * ∑ ki : Fin M × V, (z ki) ^ 2 := by
  rw [expectation_sum_sq_one_sub_smul_blockChannelLapMatrix_mulVec G h_proper h_unif γ z]
  have hle : ∑ k : Fin M, dotProduct (fun i ↦ z (k, i))
        ((1 - ((2 / (M : ℝ)) * (γ - γ ^ 2)) • G.lapMatrix ℝ).mulVec (fun i ↦ z (k, i))) ≤
      ∑ k : Fin M, consensusContractionFactor G M γ *
        dotProduct (fun i ↦ z (k, i)) (fun i ↦ z (k, i)) :=
    Finset.sum_le_sum fun k _ ↦
      dotProduct_one_sub_lapMatrix_le_consensusContractionFactor G M hγ₀ hγ₁ (hz k)
  refine hle.trans_eq ?_
  rw [← Finset.mul_sum]; simp [Fintype.sum_prod_type, dotProduct, sq]

/-- Variant of `expectation_sum_sq_one_sub_smul_blockChannelLapMatrix_le` packaged with
`IsUniformProperChannelDist`. -/
theorem expectation_sum_sq_one_sub_smul_blockChannelLapMatrix_le_of_uniform [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : Ω → G.EdgeLabeling (Fin M)} (hdist : IsUniformProperChannelDist G μ c)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {z : Fin M × V → ℝ} (hz : ∀ k : Fin M, ∑ i : V, z (k, i) = 0) :
    (∫ ω, (∑ ki : Fin M × V, (((1 - γ • blockChannelLapMatrix G (c ω)) *ᵥ z) ki) ^ 2) ∂μ) ≤
      consensusContractionFactor G M γ * ∑ ki : Fin M × V, (z ki) ^ 2 :=
  expectation_sum_sq_one_sub_smul_blockChannelLapMatrix_le G
    (isUniformProperChannelDist_iff.1 hdist).1 (isUniformProperChannelDist_iff.1 hdist).2
    hγ₀ hγ₁ hz
end ConsensusContractionFactor

end Papers.arxiv_2103_03432

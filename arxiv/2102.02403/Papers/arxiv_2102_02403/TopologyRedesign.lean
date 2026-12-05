module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandini Negi, Aranya Chakrabortty, "Optimal
   Co-Designs of Communication and Control in Bandwidth-Constrained Cyber-Physical Systems",
   arXiv:2102.02403 (v1), https://arxiv.org/abs/2102.02403. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Data.Fintype.OrderStatistic
public import Papers.arxiv_2102_02403.Topology

import Mathlib.Tactic

/-!
# Topology Redesign, CN Cost Model, and Propagation Delay Monotonicity

This module formalizes the CN computation/rent cost model, block-partition equivalence, and
Lemma 3 (``) from Section VI (``) and Appendix H of
Nandini Negi and Aranya Chakrabortty, *Optimal Co-Designs of Communication and Control in
Bandwidth-Constrained Cyber-Physical Systems* (`arXiv:2102.02403v1`). Proposition 2 and
channel-reduction theorems live in `Papers.arxiv_2102_02403.ChannelReduction`.

## Main declarations

- `Papers.arxiv_2102_02403.cnSiteComputeCost`,
  `Papers.arxiv_2102_02403.cnComputeCost`, `Papers.arxiv_2102_02403.cnComputeCostMax`,
  `Papers.arxiv_2102_02403.cnComputeCost_le_cnComputeCostMax`: CN computation overhead
  `S_{CN_c}` and its sharp global upper bound `S_{CN_c}^{\max} = (m + n - 2)^2 + 4`.
- `Papers.arxiv_2102_02403.cnRentCost`, `Papers.arxiv_2102_02403.cnTopologyRentCost`,
  `Papers.arxiv_2102_02403.cnTotalCost`: CN rent cost `S_{CN_r}` via `TauCeti.orderStatistic`
  with strict monotonicity on distinct samples.
- `Papers.arxiv_2102_02403.nnzCount`, `Papers.arxiv_2102_02403.BlockPartitionedMatrix`,
  `Papers.arxiv_2102_02403.topologyPartitionEquiv`: preservation of `interLinkCount` (`n_{cp}`)
  and `nnzCount` under `blockPermutedGain`, and the invertible block-partition map `\mathfrak{K}`.
- `Papers.arxiv_2102_02403.PhysicalCnGraph`, `Papers.arxiv_2102_02403.worstPropDelay`,
  `Papers.arxiv_2102_02403.lemma3_greedy_chain`, `Papers.arxiv_2102_02403.lemma3_tauCpr_le`:
  worst-case intra-layer propagation delay `\tau_{cpr}` and Lemma 3.

## Source correspondence

- Assumption 1 (``) and ``
- Partition map (``, ``)
- Lemma 3 (``)
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

/-! ### 1. CN Computation Cost, Rent Cost, and Monotonicity -/

section CnCostModel

/-- Per-CN computation overhead `(n_i + m_i)^2` as a strictly increasing function of total scalar
variables `d = n_i + m_i` handled by CN `i`. -/
def cnSiteComputeCost (d : ℕ) : ℕ := d ^ 2

theorem cnSiteComputeCost_def (d : ℕ) : cnSiteComputeCost d = d ^ 2 := rfl

/-- Strict monotonicity of per-CN computation overhead in node dimension sum. -/
theorem cnSiteComputeCost_strictMono : StrictMono cnSiteComputeCost := by
  intro a b hab
  simp only [cnSiteComputeCost]
  nlinarith

/-- Total CN computation overhead `S_{CN_c}(T) = \sum_{i=1}^{\mathcal{N}} (n_i + m_i)^2`. -/
def cnComputeCost {n m ncn : ℕ} (T : CyberTopology n m ncn) : ℕ :=
  ∑ i : Fin ncn, cnSiteComputeCost (T.nVec i + T.mVec i)

theorem cnComputeCost_def {n m ncn : ℕ} (T : CyberTopology n m ncn) :
    cnComputeCost T = ∑ i : Fin ncn, (T.nVec i + T.mVec i) ^ 2 := rfl

/-- Total CN computation overhead strictly increases whenever each CN's load does not decrease and
at least one CN's load strictly increases. -/
theorem cnComputeCost_lt_of_le_of_exists_lt {n₁ m₁ n₂ m₂ ncn : ℕ}
    {T₁ : CyberTopology n₁ m₁ ncn} {T₂ : CyberTopology n₂ m₂ ncn}
    (hle : ∀ i : Fin ncn, T₁.nVec i + T₁.mVec i ≤ T₂.nVec i + T₂.mVec i)
    (hlt : ∃ i : Fin ncn, T₁.nVec i + T₁.mVec i < T₂.nVec i + T₂.mVec i) :
    cnComputeCost T₁ < cnComputeCost T₂ := by
  rcases hlt with ⟨i₀, hi₀⟩
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · exact cnSiteComputeCost_strictMono.monotone (hle i)
  · exact cnSiteComputeCost_strictMono hi₀

/-- Maximum possible CN computation overhead `S_{CN_c}^{\max} = (m + n - 2)^2 + 4`. -/
def cnComputeCostMax (m n : ℕ) : ℕ := (m + n - 2) ^ 2 + 4

theorem cnComputeCostMax_def (m n : ℕ) :
    cnComputeCostMax m n = (m + n - 2) ^ 2 + 4 := rfl

theorem cnComputeCostMax_pos (m n : ℕ) : 0 < cnComputeCostMax m n := by
  simp [cnComputeCostMax]

/-- Global upper bound `S_{CN_c}(T) ≤ S_{CN_c}^{\max}` for every valid topology `T` with
`2 ≤ ncn`. -/
theorem cnComputeCost_le_cnComputeCostMax {n m ncn : ℕ} (T : CyberTopology n m ncn) :
    cnComputeCost T ≤ cnComputeCostMax m n := by
  let y : Fin ncn → ℕ := fun i ↦ T.nVec i + T.mVec i - 2
  have hy_ge : ∀ i : Fin ncn, 2 ≤ T.nVec i + T.mVec i := fun i ↦ by
    have := T.nVec_pos i
    have := T.mVec_pos i
    omega
  have hy_add : ∀ i : Fin ncn, T.nVec i + T.mVec i = y i + 2 := fun i ↦ by
    have := hy_ge i
    dsimp only [y]
    omega
  have hsum_y : ∑ i : Fin ncn, y i + 2 * ncn = m + n := by
    have h1 : ∑ i : Fin ncn, (y i + 2) = ∑ i : Fin ncn, y i + 2 * ncn := by
      simp [Finset.sum_add_distrib, mul_comm]
    have h2 : ∑ i : Fin ncn, (T.nVec i + T.mVec i) = n + m := by
      rw [Finset.sum_add_distrib, T.sum_nVec, T.sum_mVec]
    have h3 : ∑ i : Fin ncn, (T.nVec i + T.mVec i) = ∑ i : Fin ncn, (y i + 2) :=
      Finset.sum_congr rfl fun i _ ↦ hy_add i
    omega
  have hsq_le : ∑ i : Fin ncn, (y i) ^ 2 ≤ (∑ i : Fin ncn, y i) ^ 2 := by
    calc ∑ i : Fin ncn, (y i) ^ 2
        = ∑ i : Fin ncn, y i * y i := by simp only [sq]
      _ ≤ ∑ i : Fin ncn, y i * (∑ j : Fin ncn, y j) := Finset.sum_le_sum fun i _ ↦
            Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ i))
      _ = (∑ i : Fin ncn, y i) * (∑ j : Fin ncn, y j) := (Finset.sum_mul _ _ _).symm
      _ = (∑ i : Fin ncn, y i) ^ 2 := (sq _).symm
  have hcost_eq : cnComputeCost T = ∑ i : Fin ncn, (y i) ^ 2 + 4 * (∑ i : Fin ncn, y i) +
      4 * ncn := by
    calc cnComputeCost T
        = ∑ i : Fin ncn, (y i + 2) ^ 2 := by
            simp only [cnComputeCost, cnSiteComputeCost]
            exact Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (hy_add i)
      _ = ∑ i : Fin ncn, ((y i) ^ 2 + 4 * y i + 4) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = ∑ i : Fin ncn, (y i) ^ 2 + 4 * (∑ i : Fin ncn, y i) + 4 * ncn := by
            simp [Finset.sum_add_distrib, Finset.mul_sum, mul_comm]
  have htwo := T.two_le_ncn
  set a : ℕ := ncn - 2
  set S : ℕ := ∑ i : Fin ncn, y i
  have h4 : 4 * ncn = 4 * a + 8 := by omega
  have hmn_sub : m + n - 2 = S + 2 * a + 2 := by omega
  have hid : (S + 2 * a + 2) ^ 2 + 4 = (S ^ 2 + 4 * S + (4 * a + 8)) + 4 * a * S +
      4 * a * (a + 1) := by ring
  rw [cnComputeCostMax, hmn_sub, hcost_eq, h4, hid]
  change ∑ i : Fin ncn, (y i) ^ 2 + 4 * S + (4 * a + 8) ≤ _
  omega

/-- Sharpness of `cnComputeCostMax`: for any `n ≥ 2` and `m ≥ 2`, there exists a `2`-CN topology
attaining `S_{CN_c}(T) = S_{CN_c}^{\max}`. -/
theorem exists_cnComputeCost_eq_cnComputeCostMax {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ T : CyberTopology n m 2, cnComputeCost T = cnComputeCostMax m n := by
  refine ⟨{
    two_le_ncn := le_rfl
    statePerm := Equiv.refl (Fin n)
    inputPerm := Equiv.refl (Fin m)
    nVec := ![1, n - 1]
    mVec := ![1, m - 1]
    nVec_pos := fun i ↦ by fin_cases i <;> dsimp <;> omega
    mVec_pos := fun i ↦ by fin_cases i <;> dsimp <;> omega
    sum_nVec := by simp [Fin.sum_univ_two]; omega
    sum_mVec := by simp [Fin.sum_univ_two]; omega }, ?_⟩
  simp only [cnComputeCost, cnSiteComputeCost, cnComputeCostMax, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : (1 + 1 : ℕ) ^ 2 = 4 := by norm_num
  have h2 : n - 1 + (m - 1) = m + n - 2 := by omega
  rw [h1, h2, add_comm]

/-- CN rent cost `S_{CN_r}` for a given 0-indexed rank `k : Fin maxNcn` and sample vector
`samples : Fin maxNcn → ℝ`, defined via `TauCeti.orderStatistic`:
`S_{CN_r}(k) = S_{CN_c}^{\max} \mathcal{X}_{(k+1)}`. -/
noncomputable def cnRentCost (m n maxNcn : ℕ) (samples : Fin maxNcn → ℝ)
    (k : Fin maxNcn) : ℝ :=
  (cnComputeCostMax m n : ℝ) * TauCeti.orderStatistic k samples

theorem cnRentCost_def (m n maxNcn : ℕ) (samples : Fin maxNcn → ℝ) (k : Fin maxNcn) :
    cnRentCost m n maxNcn samples k =
      (cnComputeCostMax m n : ℝ) * TauCeti.orderStatistic k samples := rfl

/-- Monotonicity of `cnRentCost` in the CN rank `k`. -/
theorem cnRentCost_mono (m n maxNcn : ℕ) (samples : Fin maxNcn → ℝ) :
    Monotone (cnRentCost m n maxNcn samples) := by
  intro k₁ k₂ hk
  simp only [cnRentCost]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hfin := Fintype.orderStatistic_mono samples
    (show k₁.cast (Fintype.card_fin maxNcn).symm ≤
      k₂.cast (Fintype.card_fin maxNcn).symm from hk)
  simpa [Fintype.orderStatistic_fin] using hfin

/-- Strict monotonicity of `cnRentCost` in the CN rank `k` whenever the sample realizations are
pairwise distinct. -/
theorem cnRentCost_strictMono_of_injective (m n maxNcn : ℕ) {samples : Fin maxNcn → ℝ}
    (hinj : Function.Injective samples) :
    StrictMono (cnRentCost m n maxNcn samples) := by
  intro k₁ k₂ hk
  have hle : cnRentCost m n maxNcn samples k₁ ≤ cnRentCost m n maxNcn samples k₂ :=
    cnRentCost_mono m n maxNcn samples hk.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hmax_ne : (cnComputeCostMax m n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (cnComputeCostMax_pos m n).ne'
  have hostat : TauCeti.orderStatistic k₁ samples = TauCeti.orderStatistic k₂ samples :=
    mul_left_cancel₀ hmax_ne heq
  simp only [TauCeti.orderStatistic_def] at hostat
  have hsort := (Tuple.sort samples).injective (hinj hostat)
  exact hk.ne hsort

/-- Measurability of the `k`-th CN rent cost in the sample vector. -/
theorem measurable_cnRentCost (m n maxNcn : ℕ) (k : Fin maxNcn) :
    Measurable (fun samples : Fin maxNcn → ℝ ↦ cnRentCost m n maxNcn samples k) :=
  (TauCeti.measurable_orderStatistic k).const_mul _

/-- CN rent cost `S_{CN_r}(T)` evaluated at a valid topology `T : CyberTopology n m ncn` using
the `(ncn - 1)`-th order statistic out of `maxNcn = min m n` samples. -/
noncomputable def cnTopologyRentCost {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (samples : Fin (CyberTopology.maxNcn m n) → ℝ) : ℝ :=
  cnRentCost m n (CyberTopology.maxNcn m n) samples
    ⟨ncn - 1, lt_of_lt_of_le (Nat.sub_lt (lt_of_lt_of_le (by decide : 0 < 2) T.two_le_ncn)
      zero_lt_one) T.ncn_le_min⟩

theorem cnTopologyRentCost_def {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (samples : Fin (CyberTopology.maxNcn m n) → ℝ) :
    cnTopologyRentCost T samples = cnRentCost m n (CyberTopology.maxNcn m n) samples
      ⟨ncn - 1, lt_of_lt_of_le (Nat.sub_lt (lt_of_lt_of_le (by decide : 0 < 2) T.two_le_ncn)
        zero_lt_one) T.ncn_le_min⟩ := rfl

/-- Strict monotonicity of `cnTopologyRentCost` in the number of CNs `ncn` when `samples` are
pairwise distinct. -/
theorem cnTopologyRentCost_lt_of_ncn_lt {n m ncn₁ ncn₂ : ℕ}
    (T₁ : CyberTopology n m ncn₁) (T₂ : CyberTopology n m ncn₂)
    {samples : Fin (CyberTopology.maxNcn m n) → ℝ} (hinj : Function.Injective samples)
    (hlt : ncn₁ < ncn₂) :
    cnTopologyRentCost T₁ samples < cnTopologyRentCost T₂ samples := by
  have htwo₁ := T₁.two_le_ncn
  have htwo₂ := T₂.two_le_ncn
  refine cnRentCost_strictMono_of_injective m n (CyberTopology.maxNcn m n) hinj ?_
  change ncn₁ - 1 < ncn₂ - 1
  omega

/-- Total CN cost `S_{CN}(T) = S_{CN_r}(T) + S_{CN_c}(T)`. -/
noncomputable def cnTotalCost {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (samples : Fin (CyberTopology.maxNcn m n) → ℝ) : ℝ :=
  cnTopologyRentCost T samples + (cnComputeCost T : ℝ)

theorem cnTotalCost_def {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (samples : Fin (CyberTopology.maxNcn m n) → ℝ) :
    cnTotalCost T samples = cnTopologyRentCost T samples + (cnComputeCost T : ℝ) := rfl

end CnCostModel

/-! ### 2. Permutation Invariance and Block-Partition Bijection -/

section PermutationAndBijection

private lemma nonzeroRowCount_eq {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) :
    nonzeroRowCount K =
      (@Finset.filter (Fin m) (fun i : Fin m ↦ ∃ j : Fin n, K i j ≠ 0)
        (Classical.decPred _) Finset.univ).card := rfl

private lemma nonzeroColCount_eq {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) :
    nonzeroColCount K =
      (@Finset.filter (Fin n) (fun j : Fin n ↦ ∃ i : Fin m, K i j ≠ 0)
        (Classical.decPred _) Finset.univ).card := rfl

private lemma interLinkCount_eq {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) :
    interLinkCount K = nonzeroRowCount K + nonzeroColCount K := rfl

private lemma interTransDelay_eq {n m : ℕ} (bp : BandwidthParams)
    (K : Matrix (Fin m) (Fin n) ℝ) (bcp : ℝ) :
    interTransDelay bp K bcp = 2 * bp.kappa * ((interLinkCount K : ℝ) / bcp) := rfl

/-- Total number of nonzero entries `nnz(K)` of a real `m × n` matrix. -/
noncomputable def nnzCount {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  (@Finset.filter (Fin m × Fin n) (fun p ↦ K p.1 p.2 ≠ 0)
    (Classical.decPred _) Finset.univ).card

/-- `blockPermutedGain` preserves the number of nonzero rows `n_{row}(K)`. -/
theorem nonzeroRowCount_blockPermutedGain {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    nonzeroRowCount (blockPermutedGain T K) = nonzeroRowCount K := by
  rw [nonzeroRowCount_eq, nonzeroRowCount_eq]
  refine Finset.card_equiv T.inputPerm fun r ↦ ?_
  rw [@Finset.mem_filter, @Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, blockPermutedGain_apply]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨T.statePerm c, hc⟩, fun ⟨j, hj⟩ ↦ ⟨T.statePerm.symm j, by simpa⟩⟩

/-- `blockPermutedGain` preserves the number of nonzero columns `n_{col}(K)`. -/
theorem nonzeroColCount_blockPermutedGain {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    nonzeroColCount (blockPermutedGain T K) = nonzeroColCount K := by
  rw [nonzeroColCount_eq, nonzeroColCount_eq]
  refine Finset.card_equiv T.statePerm fun c ↦ ?_
  rw [@Finset.mem_filter, @Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, blockPermutedGain_apply]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨T.inputPerm r, hr⟩, fun ⟨i, hi⟩ ↦ ⟨T.inputPerm.symm i, by simpa⟩⟩

/-- `blockPermutedGain` preserves the total inter-layer link count `n_{cp}(K)`. -/
theorem interLinkCount_blockPermutedGain {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    interLinkCount (blockPermutedGain T K) = interLinkCount K := by
  rw [interLinkCount_eq, interLinkCount_eq, nonzeroRowCount_blockPermutedGain,
    nonzeroColCount_blockPermutedGain]

/-- `blockPermutedGain` preserves `nnz(K)`. -/
theorem nnzCount_blockPermutedGain {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    nnzCount (blockPermutedGain T K) = nnzCount K := by
  simp only [nnzCount]
  refine Finset.card_equiv (Equiv.prodCongr T.inputPerm T.statePerm) fun rc ↦ ?_
  rw [@Finset.mem_filter, @Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    blockPermutedGain_apply]

/-- `blockPermutedGain` preserves the inter-layer transmission delay `\tau_{dtr}`. -/
theorem interTransDelay_blockPermutedGain {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (bp : BandwidthParams) (K : Matrix (Fin m) (Fin n) ℝ) (bcp : ℝ) :
    interTransDelay bp (blockPermutedGain T K) bcp = interTransDelay bp K bcp := by
  rw [interTransDelay_eq, interTransDelay_eq, interLinkCount_blockPermutedGain]

/-- Recovering `K` from its block permutation `\mathcal{K}(K, T)` by inverse permutation. -/
theorem blockPermutedGain_submatrix_symm {n m ncn : ℕ} (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    (blockPermutedGain T K).submatrix T.inputPerm.symm T.statePerm.symm = K := by
  ext i j
  simp [blockPermutedGain_apply]

/-- Partitioned `m × n` block matrix `\mathcal{K}|_{\mathcal{N}}` carrying its row/column
orderings `(\mathfrak{U}, \mathfrak{X})`, positive block dimensions `(\mathbf{m}, \mathbf{n})`,
and permuted matrix entries. -/
@[ext]
structure BlockPartitionedMatrix (m n ncn : ℕ) where
  /-- At least two CN blocks (`\mathcal{N} \ge 2`). -/
  two_le_ncn : 2 ≤ ncn
  /-- Input row permutation `\mathfrak{U}`. -/
  rowPerm : Equiv.Perm (Fin m)
  /-- State column permutation `\mathfrak{X}`. -/
  colPerm : Equiv.Perm (Fin n)
  /-- Row-group sizes `\mathbf{m}`. -/
  rowSizes : Fin ncn → ℕ
  /-- Column-group sizes `\mathbf{n}`. -/
  colSizes : Fin ncn → ℕ
  /-- Positivity of row-group sizes (`1 \le m_i`). -/
  rowSizes_pos : ∀ i : Fin ncn, 1 ≤ rowSizes i
  /-- Positivity of column-group sizes (`1 \le n_i`). -/
  colSizes_pos : ∀ i : Fin ncn, 1 ≤ colSizes i
  /-- Row-group partition sum equals `m`. -/
  sum_rowSizes : ∑ i : Fin ncn, rowSizes i = m
  /-- Column-group partition sum equals `n`. -/
  sum_colSizes : ∑ i : Fin ncn, colSizes i = n
  /-- Permuted `m × n` gain matrix `U K X`. -/
  matrix : Matrix (Fin m) (Fin n) ℝ

/-- Invertible map `\mathfrak{K}(K, \cdot)` establishing a bijection between valid topologies
`CyberTopology n m ncn` and the feasible block-matrix set `\{\mathcal{K}|_{\mathcal{N}}\}`. -/
def topologyPartitionEquiv {n m ncn : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) :
    CyberTopology n m ncn ≃
      { B : BlockPartitionedMatrix m n ncn //
          B.matrix = K.submatrix B.rowPerm B.colPerm } where
  toFun T := ⟨{
    two_le_ncn := T.two_le_ncn
    rowPerm := T.inputPerm
    colPerm := T.statePerm
    rowSizes := T.mVec
    colSizes := T.nVec
    rowSizes_pos := T.mVec_pos
    colSizes_pos := T.nVec_pos
    sum_rowSizes := T.sum_mVec
    sum_colSizes := T.sum_nVec
    matrix := blockPermutedGain T K }, rfl⟩
  invFun B := {
    two_le_ncn := B.1.two_le_ncn
    statePerm := B.1.colPerm
    inputPerm := B.1.rowPerm
    nVec := B.1.colSizes
    mVec := B.1.rowSizes
    nVec_pos := B.1.colSizes_pos
    mVec_pos := B.1.rowSizes_pos
    sum_nVec := B.1.sum_colSizes
    sum_mVec := B.1.sum_rowSizes }
  left_inv _ := rfl
  right_inv B := by
    apply Subtype.ext
    ext <;> simp [B.2, blockPermutedGain_apply]

@[simp]
theorem topologyPartitionEquiv_matrix {n m ncn : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (T : CyberTopology n m ncn) :
    (topologyPartitionEquiv K T).1.matrix = blockPermutedGain T K := rfl

end PermutationAndBijection

/-! ### 3. Physical CN Graph, Propagation Delay, and Lemma 3 -/

section Lemma3

/-- Physical CN communication graph on `M_phys` candidate nodes with symmetric nonnegative
pairwise edge lengths `\ell_{i,j} = \ell_{j,i} \ge 0` and propagation speed `c > 0`. -/
@[ext]
structure PhysicalCnGraph (M_phys : ℕ) where
  /-- Pairwise physical link length `\ell_{i, j}`. -/
  edgeLen : Fin M_phys → Fin M_phys → ℝ
  /-- Symmetry `\ell_{i, j} = \ell_{j, i}`. -/
  edgeLen_symm : ∀ i j : Fin M_phys, edgeLen i j = edgeLen j i
  /-- Nonnegativity `\ell_{i, j} \ge 0`. -/
  edgeLen_nonneg : ∀ i j : Fin M_phys, 0 ≤ edgeLen i j
  /-- Propagation speed `c > 0` in the intra-layer medium. -/
  cSpeed : ℝ
  /-- Strict positivity of propagation speed. -/
  cSpeed_pos : 0 < cSpeed

/-- Maximum pairwise edge length `\max(\mathcal{L}|_S)` over a node subset `S`. -/
noncomputable def maxEdgeLen {M_phys : ℕ} (G : PhysicalCnGraph M_phys)
    (S : Finset (Fin M_phys)) : ℝ :=
  if hS : S.Nonempty then (S ×ˢ S).sup' (hS.product hS) (fun p ↦ G.edgeLen p.1 p.2) else 0

@[simp]
theorem maxEdgeLen_of_nonempty {M_phys : ℕ} (G : PhysicalCnGraph M_phys)
    {S : Finset (Fin M_phys)} (hS : S.Nonempty) :
    maxEdgeLen G S = (S ×ˢ S).sup' (hS.product hS) (fun p ↦ G.edgeLen p.1 p.2) := by
  simp only [maxEdgeLen]
  split_ifs
  rfl

theorem maxEdgeLen_nonneg {M_phys : ℕ} (G : PhysicalCnGraph M_phys)
    (S : Finset (Fin M_phys)) :
    0 ≤ maxEdgeLen G S := by
  by_cases hS : S.Nonempty
  · rw [maxEdgeLen_of_nonempty G hS]
    have hS' := hS
    obtain ⟨p, hp⟩ := hS'
    have hle : G.edgeLen (p, p).1 (p, p).2 ≤
        (S ×ˢ S).sup' (hS.product hS) (fun e ↦ G.edgeLen e.1 e.2) :=
      Finset.le_sup' (s := S ×ˢ S) (fun e : Fin M_phys × Fin M_phys ↦ G.edgeLen e.1 e.2)
        (Finset.mem_product.mpr ⟨hp, hp⟩)
    exact (G.edgeLen_nonneg p p).trans hle
  · simp [maxEdgeLen, hS]

theorem maxEdgeLen_mono {M_phys : ℕ} (G : PhysicalCnGraph M_phys)
    {S₁ S₂ : Finset (Fin M_phys)} (hsub : S₁ ⊆ S₂) :
    maxEdgeLen G S₁ ≤ maxEdgeLen G S₂ := by
  by_cases h₁ : S₁.Nonempty
  · have h₂ : S₂.Nonempty := h₁.mono hsub
    rw [maxEdgeLen_of_nonempty G h₁, maxEdgeLen_of_nonempty G h₂]
    refine Finset.sup'_le (h₁.product h₁) _ fun e he ↦ ?_
    exact Finset.le_sup' (s := S₂ ×ˢ S₂) (fun p ↦ G.edgeLen p.1 p.2)
      (Finset.product_subset_product hsub hsub he)
  · rw [maxEdgeLen]
    split_ifs
    exact maxEdgeLen_nonneg G S₂

/-- Worst-case intra-layer propagation delay `\tau_{cpr}(S) = (1 / c) \max(\mathcal{L}|_S)`. -/
noncomputable def worstPropDelay {M_phys : ℕ} (G : PhysicalCnGraph M_phys)
    (S : Finset (Fin M_phys)) : ℝ :=
  (1 / G.cSpeed) * maxEdgeLen G S

theorem worstPropDelay_def {M_phys : ℕ} (G : PhysicalCnGraph M_phys)
    (S : Finset (Fin M_phys)) :
    worstPropDelay G S = (1 / G.cSpeed) * maxEdgeLen G S := rfl

/-- Worst-case intra-layer propagation delay on an embedded `N`-CN subset
`V : Fin N ↪ Fin M_phys`. -/
noncomputable def worstPropDelayEmb {M_phys N : ℕ} (G : PhysicalCnGraph M_phys)
    (V : Fin N ↪ Fin M_phys) : ℝ :=
  worstPropDelay G (Finset.univ.map V)

theorem worstPropDelay_mono {M_phys : ℕ} (G : PhysicalCnGraph M_phys)
    {S₁ S₂ : Finset (Fin M_phys)} (hsub : S₁ ⊆ S₂) :
    worstPropDelay G S₁ ≤ worstPropDelay G S₂ :=
  mul_le_mul_of_nonneg_left (maxEdgeLen_mono G hsub) (by positivity [G.cSpeed_pos])

/-- Single greedy deletion step for worst-case intra-layer propagation delay: given `2 ≤ S.card`,
choosing a pair `(p, q) ∈ S ×ˢ S` attaining the maximum edge length and removing `p` yields
`S.erase p` with cardinality `S.card - 1` and `worstPropDelay G (S.erase p) ≤ worstPropDelay G S`.
-/
theorem exists_erase_worstPropDelay_le {M_phys : ℕ} (G : PhysicalCnGraph M_phys)
    {S : Finset (Fin M_phys)} (hS : 2 ≤ S.card) :
    ∃ p ∈ S, (S.erase p).card = S.card - 1 ∧
      worstPropDelay G (S.erase p) ≤ worstPropDelay G S := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e, he, _⟩ := Finset.exists_mem_eq_sup' (hne.product hne)
    (fun p : Fin M_phys × Fin M_phys ↦ G.edgeLen p.1 p.2)
  have hp : e.1 ∈ S := (Finset.mem_product.mp he).1
  refine ⟨e.1, hp, Finset.card_erase_of_mem hp, worstPropDelay_mono G (Finset.erase_subset _ _)⟩

/-- Recursive greedy deletion sequence deleting one endpoint of a maximum-length edge `d` times.
-/
noncomputable def greedyCnDrop {M_phys : ℕ} (G : PhysicalCnGraph M_phys) :
    ℕ → Finset (Fin M_phys) → Finset (Fin M_phys)
  | 0, S => S
  | d + 1, S =>
    let S' := greedyCnDrop G d S
    if h : 2 ≤ S'.card then
      S'.erase (Classical.choose (exists_erase_worstPropDelay_le G h))
    else S'

private lemma greedyCnDrop_props {M_phys : ℕ} (G : PhysicalCnGraph M_phys)
    (S₀ : Finset (Fin M_phys)) (d : ℕ) (hd : d + 2 ≤ S₀.card) :
    (greedyCnDrop G d S₀).card = S₀.card - d ∧
      greedyCnDrop G d S₀ ⊆ S₀ ∧
      2 ≤ (greedyCnDrop G d S₀).card := by
  induction d with
  | zero =>
    dsimp only [greedyCnDrop]
    rw [Nat.sub_zero]
    exact ⟨rfl, Finset.Subset.rfl, by omega⟩
  | succ d ih =>
    obtain ⟨hcard, hsub, h2⟩ := ih (by omega)
    rw [greedyCnDrop]
    split_ifs
    have hspec := Classical.choose_spec (exists_erase_worstPropDelay_le G h2)
    refine ⟨?_, (Finset.erase_subset _ _).trans hsub, ?_⟩
    · rw [hspec.2.1, hcard]
      omega
    · rw [hspec.2.1, hcard]
      omega

private lemma greedyCnDrop_worstPropDelay_antitone {M_phys : ℕ} (G : PhysicalCnGraph M_phys)
    (S₀ : Finset (Fin M_phys)) (d : ℕ) (hd : d + 1 + 2 ≤ S₀.card) :
    worstPropDelay G (greedyCnDrop G (d + 1) S₀) ≤
      worstPropDelay G (greedyCnDrop G d S₀) := by
  have h2 : 2 ≤ (greedyCnDrop G d S₀).card := (greedyCnDrop_props G S₀ d (by omega)).2.2
  rw [greedyCnDrop]
  split_ifs
  exact (Classical.choose_spec (exists_erase_worstPropDelay_le G h2)).2.2

/-- Greedy monotone deletion chain: for any physical CN embedding
`V_in : Fin N_m ↪ Fin M_phys` (`2 ≤ N_m`), greedy deletion of a maximum-edge endpoint builds
subsets `V_set 2 ⊂ V_set 3 ⊂ ⋯ ⊂ V_set N_m` with `(V_set k).card = k` and monotone worst-case
propagation delays `worstPropDelay G (V_set 2) ≤ ⋯ ≤ worstPropDelay G (V_set N_m)`. -/
theorem lemma3_greedy_chain {M_phys N_m : ℕ} (G : PhysicalCnGraph M_phys)
    (hNm : 2 ≤ N_m) (V_in : Fin N_m ↪ Fin M_phys) :
    ∃ V_set : ℕ → Finset (Fin M_phys),
      V_set N_m = Finset.univ.map V_in ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ N_m → (V_set k).card = k ∧ V_set k ⊆ Finset.univ.map V_in) ∧
      (∀ k : ℕ, 2 ≤ k → k < N_m →
        ∃ p ∈ V_set (k + 1), V_set k = (V_set (k + 1)).erase p) ∧
      (∀ j k : ℕ, 2 ≤ j → j ≤ k → k ≤ N_m →
        worstPropDelay G (V_set j) ≤ worstPropDelay G (V_set k)) := by
  let S₀ : Finset (Fin M_phys) := Finset.univ.map V_in
  have hS₀_card : S₀.card = N_m := by simp [S₀]
  have hS₀_2 : 2 ≤ S₀.card := by simpa [hS₀_card] using hNm
  let V_set : ℕ → Finset (Fin M_phys) := fun k ↦ greedyCnDrop G (N_m - k) S₀
  refine ⟨V_set, ?_, ?_, ?_, ?_⟩
  · simp [V_set, greedyCnDrop, S₀]
  · intro k hk2 hkN
    have hd : (N_m - k) + 2 ≤ S₀.card := by omega
    obtain ⟨hc, hsub, _⟩ := greedyCnDrop_props G S₀ (N_m - k) hd
    exact ⟨by rw [hc, hS₀_card]; omega, hsub⟩
  · intro k hk2 hkN
    have hd : (N_m - (k + 1)) + 2 ≤ S₀.card := by omega
    have h2 : 2 ≤ (V_set (k + 1)).card :=
      (greedyCnDrop_props G S₀ (N_m - (k + 1)) hd).2.2
    have hsub_eq : N_m - k = (N_m - (k + 1)) + 1 := by omega
    dsimp only [V_set] at h2 ⊢
    rw [hsub_eq, greedyCnDrop]
    split_ifs
    exact ⟨Classical.choose (exists_erase_worstPropDelay_le G h2),
      (Classical.choose_spec (exists_erase_worstPropDelay_le G h2)).1, rfl⟩
  · intro j k hj hjk hkN
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hjk ih =>
      have hkN' : k ≤ N_m := Nat.le_of_succ_le hkN
      have hd : (N_m - (k + 1)) + 1 + 2 ≤ S₀.card := by omega
      have hstep := greedyCnDrop_worstPropDelay_antitone G S₀ (N_m - (k + 1)) hd
      have hsub_eq : N_m - k = (N_m - (k + 1)) + 1 := by omega
      have hstep' : worstPropDelay G (V_set k) ≤ worstPropDelay G (V_set (k + 1)) := by
        simpa [V_set, hsub_eq] using hstep
      exact (ih hkN').trans hstep'

/-- CN subset monotonicity: for any `N` with `2 ≤ N ≤ N_m`, there exists an
`N`-CN subset `V_sub : Fin N ↪ Fin M_phys` factoring through `V_in` such that every subset
`S ⊆ Finset.univ.map V_sub` (corresponding to any `N`-CN topology implemented over `V_sub`) has
worst-case intra-layer propagation delay at most `worstPropDelayEmb G V_in`. -/
theorem lemma3_tauCpr_le {M_phys N N_m : ℕ} (G : PhysicalCnGraph M_phys)
    (V_in : Fin N_m ↪ Fin M_phys) (hN : 2 ≤ N) (hNm : N ≤ N_m) :
    ∃ V_sub : Fin N ↪ Fin M_phys,
      (∀ i : Fin N, V_sub i ∈ Set.range V_in) ∧
      worstPropDelayEmb G V_sub ≤ worstPropDelayEmb G V_in ∧
      ∀ S : Finset (Fin M_phys), S ⊆ Finset.univ.map V_sub →
        worstPropDelay G S ≤ worstPropDelayEmb G V_in := by
  obtain ⟨V_set, htop, hprops, _, hmono⟩ := lemma3_greedy_chain G (hN.trans hNm) V_in
  obtain ⟨hcard, hsub⟩ := hprops N hN hNm
  have heq : Fin N ≃ V_set N := (Finset.equivFinOfCardEq hcard).symm
  let V_sub : Fin N ↪ Fin M_phys :=
    ⟨fun i ↦ (heq i).1, fun a b h ↦ heq.injective (Subtype.ext h)⟩
  have hmap : Finset.univ.map V_sub = V_set N := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, V_sub]
    constructor
    · rintro ⟨i, rfl⟩
      exact (heq i).2
    · intro hx
      refine ⟨heq.symm ⟨x, hx⟩, ?_⟩
      change (heq (heq.symm ⟨x, hx⟩)).1 = x
      rw [Equiv.apply_symm_apply]
  have hle : worstPropDelayEmb G V_sub ≤ worstPropDelayEmb G V_in := by
    simp only [worstPropDelayEmb, hmap, ← htop]
    exact hmono N N_m hN hNm le_rfl
  refine ⟨V_sub, fun i ↦ ?_, hle, fun S hS ↦ (worstPropDelay_mono G hS).trans hle⟩
  have hx : V_sub i ∈ Finset.univ.map V_in := hsub (by rw [← hmap]; simp)
  simpa [Set.mem_range] using hx

end Lemma3

end Papers.arxiv_2102_02403

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron R. Wolfe, Jingkang Yang, Fangshuo
   Liao, Arindam Chowdhury, Chen Dun, Artun Bayer, Santiago Segarra, Anastasios Kyrillidis,
   "GIST: Distributed Training for Large-Scale Graph Convolutional Networks", ICML 2022 /
   arXiv:2102.10424 (updated 2022-03-14), https://arxiv.org/abs/2102.10424. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_10424.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Sub-GCN Mask Equivalence, Aggregation Spectrum, and Transformed Feature Properties

This module establishes the structural properties of multi-layer sub-GCN partitioning and
aggregation, one-hidden-layer mask and trajectory identities, the `[0, 2]` spectral enclosure of
the normalized self-loop aggregation matrix `\bar{\mathbf{A}}`, boundedness of transformed node
features under balanced degrees, and linear-independence sufficiency for transformed
non-parallelism.

## Main declarations

- **Multi-layer sub-GCN masks, weights, forward pass, and aggregation**:
  `subGCNMask_zero`, `subGCNMask_last`, `subGCNMask_hidden`, `subGCNMask_eq_zero_or_one`,
  `subGCNMask_nonneg`, `subGCNMask_le_one`, `subGCNMask_mul_self`, `subGCNMask_mul_ne_zero`,
  `subGCNMask_sum`, `subGCNWeights_idempotent`, `subGCNSubmatrixForward`,
  `subGCNForward_eq_subGCNSubmatrixForward`, `subGCNForward_eq_zero_of_mask_eq_zero`,
  `subGCNForward_coord_masked`, `subAggWeights_eq_hidden_block`,
  `subAggWeights_eq_hidden_unallocated`, `subAggWeights_eq_input_block`,
  `subAggWeights_eq_output_block`.
- **One-hidden-layer mask and averaging identities**:
  `maskEntry_eq_zero_or_one`, `maskEntry_nonneg`, `maskEntry_le_one`, `maskEntry_mul_self`,
  `maskEntry_mul_ne_zero`, `sum_maskEntry`, `sum_subGcnPred_eq_gcnOneLayerRaw`,
  `inv_card_smul_sum_subGcnPred`.
- **Trajectory and mask-freezing identities**:
  `gistGrad_eq_zero_of_maskEntry_eq_zero`, `gistLocalTrajectory_eq_init_of_maskEntry_eq_zero`,
  `gistGlobalIter_succ_eq_local`.
- **Spectral theory and entrywise bounds for `aggMatrix G`**:
  `two_smul_one_sub_aggMatrix_eq`, `dotProduct_aggMatrix_mulVec_eq_half_sum`,
  `posSemidef_aggMatrix`, `eigenvalues₀_aggMatrix_nonneg`, `minEigenvalue_aggMatrix_nonneg`,
  `posDef_aggMatrix_of_aggMatrixNonzeroMinEig`, `posSemidef_two_smul_one_sub_aggMatrix`,
  `dotProduct_aggMatrix_mulVec_le_two_mul`, `eigenvalues₀_aggMatrix_le_two`,
  `maxEigenvalue_aggMatrix_le_two`, `l2_opNorm_aggMatrix_le_two`,
  `maxEigenvalue_aggMatrix_eq_two_of_adj`, `aggMatrix_nonneg`, `aggSquaredL11_nonneg`,
  `aggSquaredL11_le`.
- **Transformed feature norm and non-parallelism**:
  `transformedFeature_norm_le_one`, `transformedFeature_ne_zero_of_nonParallel`,
  `linearIndependent_transformedFeature`, `transformedNonParallel_of_linearIndependent`.

## Source correspondence

Corresponds to `example_paper.tex` (ICML 2022 / `arXiv:2102.10424`, updated 2022-03-14):
- Section 2 (Equation (2), Algorithm 1, `example_paper.tex:281-328`):
  multi-layer mask properties, `subGCNWeights_idempotent`, `subGCNSubmatrixForward`,
  `subGCNForward_coord_masked`, and `subAggWeights_eq_*`.
- Appendix C.1 & C.5 (Equation (3), `example_paper.tex:1109-1125, 1259-1262`):
  one-hidden-layer mask properties, `sum_subGcnPred_eq_gcnOneLayerRaw`,
  `inv_card_smul_sum_subGcnPred`, and mask-freezing trajectory reduction.
- Appendix C.2 & C.6 (Equation (4), Assumptions 2–4, Properties 1–2,
  `example_paper.tex:1140-1186, 1405-1420`):
  spectral bounds on `aggMatrix G`, `transformedFeature_norm_le_one`, and non-parallelism.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2102_10424

/-! ### 1. Multi-Layer Sub-GCN Masks, Weights, Forward Pass, and Aggregation -/

section MultiLayerMaskAndAgg

/-- Input layer `ℓ = 0` is never partitioned: `subGCNMask` is identically `1`. -/
@[simp]
theorem subGCNMask_zero {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m) (j : Fin m)
    (r : Fin (dims 0)) :
    subGCNMask dims part j 0 r = 1 := by
  rw [subGCNMask_def]
  simp

/-- Output layer `ℓ = Fin.last L` is never partitioned: `subGCNMask` is identically `1`. -/
theorem subGCNMask_last {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m) (j : Fin m)
    (r : Fin (dims (Fin.last L))) :
    subGCNMask dims part j (Fin.last L) r = 1 := by
  rw [subGCNMask_def]
  simp

/-- At every hidden layer (`ℓ.val ≠ 0` and `ℓ.val ≠ L`), `subGCNMask` equals the indicator
`\mathbb{I}\{\mathrm{part}_\ell(r) = j\}`. -/
theorem subGCNMask_hidden {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m) (j : Fin m)
    {ℓ : Fin (L + 1)} (h0 : ℓ.val ≠ 0) (hL : ℓ.val ≠ L) (r : Fin (dims ℓ)) :
    subGCNMask dims part j ℓ r = if part ℓ r = j then 1 else 0 := by
  rw [subGCNMask_def, ite_eq_right_iff]
  intro h
  exact absurd h (not_or.mpr ⟨h0, hL⟩)

/-- Every entry of `subGCNMask` is either `0` or `1`. -/
theorem subGCNMask_eq_zero_or_one {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m) (j : Fin m)
    (ℓ : Fin (L + 1)) (r : Fin (dims ℓ)) :
    subGCNMask dims part j ℓ r = 0 ∨ subGCNMask dims part j ℓ r = 1 := by
  rw [subGCNMask_def]
  split_ifs <;> simp

/-- Every entry of `subGCNMask` is nonnegative. -/
theorem subGCNMask_nonneg {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m) (j : Fin m)
    (ℓ : Fin (L + 1)) (r : Fin (dims ℓ)) :
    0 ≤ subGCNMask dims part j ℓ r := by
  rcases subGCNMask_eq_zero_or_one dims part j ℓ r with h | h <;> simp [h]

/-- Every entry of `subGCNMask` is at most `1`. -/
theorem subGCNMask_le_one {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m) (j : Fin m)
    (ℓ : Fin (L + 1)) (r : Fin (dims ℓ)) :
    subGCNMask dims part j ℓ r ≤ 1 := by
  rcases subGCNMask_eq_zero_or_one dims part j ℓ r with h | h <;> simp [h]

/-- `subGCNMask` is idempotent: `M^2 = M`. -/
@[simp]
theorem subGCNMask_mul_self {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m) (j : Fin m)
    (ℓ : Fin (L + 1)) (r : Fin (dims ℓ)) :
    subGCNMask dims part j ℓ r * subGCNMask dims part j ℓ r = subGCNMask dims part j ℓ r := by
  rcases subGCNMask_eq_zero_or_one dims part j ℓ r with h | h <;> simp [h]

/-- At any hidden layer, distinct sub-GCNs have disjoint masks. -/
theorem subGCNMask_mul_ne_zero {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m) {j j' : Fin m} (hjj : j ≠ j')
    {ℓ : Fin (L + 1)} (h0 : ℓ.val ≠ 0) (hL : ℓ.val ≠ L) (r : Fin (dims ℓ)) :
    subGCNMask dims part j ℓ r * subGCNMask dims part j' ℓ r = 0 := by
  rw [subGCNMask_hidden dims part j h0 hL r, subGCNMask_hidden dims part j' h0 hL r]
  by_cases h : part ℓ r = j <;> simp [h, hjj]

/-- At any hidden layer, the sub-GCN masks partition the neurons: their sum over `j` is `1`. -/
theorem subGCNMask_sum {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    {ℓ : Fin (L + 1)} (h0 : ℓ.val ≠ 0) (hL : ℓ.val ≠ L) (r : Fin (dims ℓ)) :
    ∑ j : Fin m, subGCNMask dims part j ℓ r = 1 := by
  simp_rw [subGCNMask_hidden dims part _ h0 hL r]
  rw [Finset.sum_ite_eq Finset.univ (part ℓ r)]
  simp

/-- Characterization of entries where `subGCNMask` equals `1`. -/
theorem subGCNMask_eq_one_iff {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m) (j : Fin m)
    (ℓ : Fin (L + 1)) (r : Fin (dims ℓ)) :
    subGCNMask dims part j ℓ r = 1 ↔ ℓ.val = 0 ∨ ℓ.val = L ∨ part ℓ r = j := by
  rw [subGCNMask_def]
  by_cases h0 : ℓ.val = 0 <;> by_cases hL : ℓ.val = L <;> by_cases h2 : part ℓ r = j <;>
    simp [h0, hL, h2]

/-- Restricting already-masked sub-GCN weights leaves them unchanged. -/
@[simp]
theorem subGCNWeights_idempotent {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ) (j : Fin m) :
    subGCNWeights dims part (subGCNWeights dims part Θ j) j = subGCNWeights dims part Θ j := by
  funext ℓ
  ext r s
  simp only [subGCNWeights_apply]
  calc
    subGCNMask dims part j ℓ.castSucc r *
        (subGCNMask dims part j ℓ.castSucc r * Θ ℓ r s * subGCNMask dims part j ℓ.succ s) *
        subGCNMask dims part j ℓ.succ s
      = (subGCNMask dims part j ℓ.castSucc r * subGCNMask dims part j ℓ.castSucc r) *
          Θ ℓ r s * (subGCNMask dims part j ℓ.succ s * subGCNMask dims part j ℓ.succ s) := by
          ring
    _ = subGCNMask dims part j ℓ.castSucc r * Θ ℓ r s * subGCNMask dims part j ℓ.succ s := by
          rw [subGCNMask_mul_self, subGCNMask_mul_self]

/-- Active neuron subtype at layer `ℓ` for sub-GCN `j`. -/
abbrev ActiveNeuron {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m) (j : Fin m) (ℓ : Fin (L + 1)) : Type :=
  {r : Fin (dims ℓ) // ℓ.val = 0 ∨ ℓ.val = L ∨ part ℓ r = j}

/-- Submatrix-restricted multi-layer sub-GCN forward pass `\mathbf{H}_\ell^{(j)}` operating
directly on the active coordinate subtypes `ActiveNeuron`
(`\eqref{sub_gcn_forward}`, `example_paper.tex:285-289`). -/
def subGCNSubmatrixForward {V : Type*} [Fintype V] (A : Matrix V V ℝ) {L m : ℕ}
    (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ → ℝ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (X : Matrix V (Fin (dims 0)) ℝ)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (j : Fin m) :
    ∀ ℓ : ℕ, (hℓ : ℓ ≤ L) → Matrix V (ActiveNeuron dims part j ⟨ℓ, Nat.lt_succ_of_le hℓ⟩) ℝ
  | 0, _ => Matrix.of fun i r ↦ X i r.1
  | k + 1, hk =>
      let Hprev := subGCNSubmatrixForward A dims σ part X Θ j k (Nat.le_of_lt hk)
      let Wsub : Matrix (ActiveNeuron dims part j ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩)
          (ActiveNeuron dims part j ⟨k + 1, Nat.lt_succ_of_le hk⟩) ℝ :=
        (Θ ⟨k, hk⟩).submatrix (fun r ↦ r.1) (fun s ↦ s.1)
      Matrix.of fun i s ↦ σ ⟨k, hk⟩ ((A * Hprev * Wsub) i s)

/-- Base layer `ℓ = 0` of `subGCNSubmatrixForward`. -/
@[simp]
theorem subGCNSubmatrixForward_zero {V : Type*} [Fintype V] (A : Matrix V V ℝ) {L m : ℕ}
    (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ → ℝ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (X : Matrix V (Fin (dims 0)) ℝ)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (j : Fin m) (h0 : 0 ≤ L) (i : V) (r : ActiveNeuron dims part j ⟨0, Nat.lt_succ_of_le h0⟩) :
    subGCNSubmatrixForward A dims σ part X Θ j 0 h0 i r = X i r.1 := by
  rfl

/-- Inductive step `k + 1` of `subGCNSubmatrixForward`. -/
@[simp]
theorem subGCNSubmatrixForward_succ {V : Type*} [Fintype V] (A : Matrix V V ℝ) {L m : ℕ}
    (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ → ℝ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (X : Matrix V (Fin (dims 0)) ℝ)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (j : Fin m) (k : ℕ) (hk : k + 1 ≤ L) (i : V)
    (s : ActiveNeuron dims part j ⟨k + 1, Nat.lt_succ_of_le hk⟩) :
    subGCNSubmatrixForward A dims σ part X Θ j (k + 1) hk i s =
      σ ⟨k, hk⟩ ((A * subGCNSubmatrixForward A dims σ part X Θ j k (Nat.le_of_lt hk) *
        ((Θ ⟨k, hk⟩).submatrix
          (fun r : ActiveNeuron dims part j ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ ↦ r.1)
          (fun s : ActiveNeuron dims part j ⟨k + 1, Nat.lt_succ_of_le hk⟩ ↦ s.1))) i s) := by
  rfl

/-- On every active coordinate `s` (where `subGCNMask = 1`), the ambient masked forward pass
`subGCNForward` agrees identically with the submatrix-restricted pass `subGCNSubmatrixForward` for
any activation `σ`. -/
theorem subGCNForward_eq_subGCNSubmatrixForward {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    {L m : ℕ} (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ → ℝ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (X : Matrix V (Fin (dims 0)) ℝ)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (j : Fin m) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (i : V) (s : Fin (dims ⟨ℓ, Nat.lt_succ_of_le hℓ⟩))
      (hs : subGCNMask dims part j ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ s = 1),
      subGCNForward A dims σ part X Θ j ℓ hℓ i s =
        subGCNSubmatrixForward A dims σ part X Θ j ℓ hℓ i
          ⟨s, (subGCNMask_eq_one_iff dims part j _ s).mp hs⟩
  | 0, _, _, _, _ => by
      rw [subGCNForward_def, gcnForward_zero, subGCNSubmatrixForward_zero]
  | k + 1, hk, i, s, hs => by
      rw [subGCNForward_def, gcnForward_succ, gcnLayerForward_apply, subGCNSubmatrixForward_succ]
      congr 1
      have hs' : subGCNMask dims part j (⟨k, hk⟩ : Fin L).succ s = 1 := hs
      simp only [Matrix.mul_apply, subGCNWeights_apply, hs', mul_one, Matrix.submatrix_apply]
      let Hamb : Matrix V (Fin (dims ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩)) ℝ :=
        gcnForward A dims σ X (subGCNWeights dims part Θ j) k (Nat.le_of_lt hk)
      let Hsub : Matrix V (ActiveNeuron dims part j ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩) ℝ :=
        subGCNSubmatrixForward A dims σ part X Θ j k (Nat.le_of_lt hk)
      change ∑ r : Fin (dims ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩),
          (∑ i' : V, A i i' * Hamb i' r) *
            (subGCNMask dims part j ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ r * Θ ⟨k, hk⟩ r s) =
        ∑ r : ActiveNeuron dims part j ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩,
          (∑ i' : V, A i i' * Hsub i' r) * Θ ⟨k, hk⟩ r.1 s
      have hih :
          ∀ r : ActiveNeuron dims part j ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩,
            (∑ i' : V, A i i' * Hamb i' r.1) = ∑ i' : V, A i i' * Hsub i' r := by
        intro r
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        have hr1 : subGCNMask dims part j ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ r.1 = 1 :=
          (subGCNMask_eq_one_iff dims part j _ r.1).mpr r.2
        have heq := subGCNForward_eq_subGCNSubmatrixForward A dims σ part X Θ j k (Nat.le_of_lt hk)
          i' r.1 hr1
        rw [subGCNForward_def] at heq
        congr 1
      have hzero :
          ∀ r : Fin (dims ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩),
            ¬ ((⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ : Fin (L + 1)).val = 0 ∨
                (⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ : Fin (L + 1)).val = L ∨
                part ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ r = j) →
              (∑ i' : V, A i i' * Hamb i' r) *
                (subGCNMask dims part j ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ r *
                  Θ ⟨k, hk⟩ r s) = 0 := by
        intro r hr
        rcases subGCNMask_eq_zero_or_one dims part j
            ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ r with h0 | h1
        · simp [h0]
        · exact absurd ((subGCNMask_eq_one_iff dims part j _ r).mp h1) hr
      rw [← Finset.sum_filter_of_ne
        (p := fun r ↦ (⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ : Fin (L + 1)).val = 0 ∨
          (⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ : Fin (L + 1)).val = L ∨
          part ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ r = j)
        (fun r _ hne ↦ by_contra fun hnot ↦ hne (hzero r hnot))]
      symm
      refine Finset.sum_bij (fun r _ ↦ r.1) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩
      · intro r₁ _ r₂ _ h; exact Subtype.ext h
      · intro r hr
        exact ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩
      · intro r _
        have hr1 : subGCNMask dims part j ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ r.1 = 1 :=
          (subGCNMask_eq_one_iff dims part j _ r.1).mpr r.2
        rw [hih r, hr1, one_mul]

/-- When all activations preserve zero (`σ ℓ 0 = 0`), any coordinate with `subGCNMask = 0` has
zero output in `subGCNForward`. -/
theorem subGCNForward_eq_zero_of_mask_eq_zero {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    {L m : ℕ} (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ → ℝ) (hσ : ∀ ℓ : Fin L, σ ℓ 0 = 0)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (X : Matrix V (Fin (dims 0)) ℝ)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (j : Fin m) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (i : V) (s : Fin (dims ⟨ℓ, Nat.lt_succ_of_le hℓ⟩)),
      subGCNMask dims part j ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ s = 0 →
      subGCNForward A dims σ part X Θ j ℓ hℓ i s = 0
  | 0, _, _, s, hs => by
      have h1 : subGCNMask dims part j 0 s = 1 := subGCNMask_zero dims part j s
      exact absurd (h1.symm.trans hs) one_ne_zero
  | k + 1, hk, i, s, hs => by
      rw [subGCNForward_def, gcnForward_succ, gcnLayerForward_apply]
      let Hk : Matrix V (Fin (dims (⟨k, hk⟩ : Fin L).castSucc)) ℝ :=
        gcnForward A dims σ X (subGCNWeights dims part Θ j) k (Nat.le_of_lt hk)
      change σ ⟨k, hk⟩ ((A * Hk * subGCNWeights dims part Θ j ⟨k, hk⟩) i s) = 0
      have hzero : (A * Hk * subGCNWeights dims part Θ j ⟨k, hk⟩) i s = 0 := by
        simp [Matrix.mul_apply, subGCNWeights_apply, hs]
      rw [hzero, hσ]

/-- When all activations preserve zero (`σ ℓ 0 = 0`), every coordinate of `subGCNForward` is
fixed under multiplication by `subGCNMask`. -/
theorem subGCNForward_coord_masked {V : Type*} [Fintype V] (A : Matrix V V ℝ) {L m : ℕ}
    (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ → ℝ) (hσ : ∀ ℓ : Fin L, σ ℓ 0 = 0)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (X : Matrix V (Fin (dims 0)) ℝ)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (j : Fin m) (ℓ : ℕ) (hℓ : ℓ ≤ L) (i : V)
    (s : Fin (dims ⟨ℓ, Nat.lt_succ_of_le hℓ⟩)) :
    subGCNForward A dims σ part X Θ j ℓ hℓ i s =
      subGCNMask dims part j ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ s *
        subGCNForward A dims σ part X Θ j ℓ hℓ i s := by
  rcases subGCNMask_eq_zero_or_one dims part j ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ s with h0 | h1
  · rw [h0, zero_mul,
      subGCNForward_eq_zero_of_mask_eq_zero A dims σ hσ part X Θ j ℓ hℓ i s h0]
  · rw [h1, one_mul]

private lemma subAggWeights_eq_of_unique_mask {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (Θloc : Fin m → ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    {ℓ : Fin L} {r : Fin (dims ℓ.castSucc)} {s : Fin (dims ℓ.succ)} {j₀ : Fin m}
    (h1 : subGCNMask dims part j₀ ℓ.castSucc r * subGCNMask dims part j₀ ℓ.succ s = 1)
    (h0 : ∀ j : Fin m, j ≠ j₀ →
      subGCNMask dims part j ℓ.castSucc r * subGCNMask dims part j ℓ.succ s = 0) :
    subAggWeights dims part Θ Θloc ℓ r s = Θloc j₀ ℓ r s := by
  rw [subAggWeights_apply]
  have hsum :
      ∑ j : Fin m,
        subGCNMask dims part j ℓ.castSucc r * subGCNMask dims part j ℓ.succ s *
          (Θloc j ℓ r s - Θ ℓ r s) = Θloc j₀ ℓ r s - Θ ℓ r s := by
    rw [Finset.sum_eq_single j₀]
    · rw [h1, one_mul]
    · intro j _ hj; rw [h0 j hj, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  rw [hsum]
  ring

/-- At any hidden-to-hidden layer (`0 < ℓ.val` and `ℓ.val + 1 < L`), `subAggWeights` adopts the
local weight `Θloc j ℓ r s` on the block `(r, s)` assigned to worker `j`. -/
theorem subAggWeights_eq_hidden_block {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (Θloc : Fin m → ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    {ℓ : Fin L} (h0 : 0 < ℓ.val) (hL : ℓ.val + 1 < L)
    {r : Fin (dims ℓ.castSucc)} {s : Fin (dims ℓ.succ)} {j : Fin m}
    (hr : part ℓ.castSucc r = j) (hs : part ℓ.succ s = j) :
    subAggWeights dims part Θ Θloc ℓ r s = Θloc j ℓ r s := by
  have hc0 : ℓ.castSucc.val ≠ 0 := by simp [h0.ne']
  have hcL : ℓ.castSucc.val ≠ L := by simp; omega
  have hs0 : ℓ.succ.val ≠ 0 := by simp
  have hsL : ℓ.succ.val ≠ L := by simp [hL.ne]
  refine subAggWeights_eq_of_unique_mask dims part Θ Θloc ?_ ?_
  · rw [subGCNMask_hidden dims part j hc0 hcL r, subGCNMask_hidden dims part j hs0 hsL s]
    simp [hr, hs]
  · intro j' hj'
    rw [subGCNMask_hidden dims part j' hc0 hcL r, subGCNMask_hidden dims part j' hs0 hsL s]
    simp [hr, hj'.symm]

/-- At any hidden-to-hidden layer (`0 < ℓ.val` and `ℓ.val + 1 < L`), `subAggWeights` preserves
unallocated cross-worker entries (`part ℓ.castSucc r ≠ part ℓ.succ s`). -/
theorem subAggWeights_eq_hidden_unallocated {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (Θloc : Fin m → ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    {ℓ : Fin L} (h0 : 0 < ℓ.val) (hL : ℓ.val + 1 < L)
    {r : Fin (dims ℓ.castSucc)} {s : Fin (dims ℓ.succ)}
    (hne : part ℓ.castSucc r ≠ part ℓ.succ s) :
    subAggWeights dims part Θ Θloc ℓ r s = Θ ℓ r s := by
  have hc0 : ℓ.castSucc.val ≠ 0 := by simp [h0.ne']
  have hcL : ℓ.castSucc.val ≠ L := by simp; omega
  have hs0 : ℓ.succ.val ≠ 0 := by simp
  have hsL : ℓ.succ.val ≠ L := by simp [hL.ne]
  rw [subAggWeights_apply]
  have hsum :
      ∑ j : Fin m,
        subGCNMask dims part j ℓ.castSucc r * subGCNMask dims part j ℓ.succ s *
          (Θloc j ℓ r s - Θ ℓ r s) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [subGCNMask_hidden dims part j hc0 hcL r, subGCNMask_hidden dims part j hs0 hsL s]
    by_cases hr : part ℓ.castSucc r = j
    · have hs' : part ℓ.succ s ≠ j := fun h ↦ hne (hr.trans h.symm)
      simp [hr, hs']
    · simp [hr]
  rw [hsum, add_zero]

/-- At the input-to-hidden layer (`ℓ.val = 0` with `1 < L`), `subAggWeights` adopts the local
weight of the worker owning the output neuron `s`. -/
theorem subAggWeights_eq_input_block {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (Θloc : Fin m → ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    {ℓ : Fin L} (h0 : ℓ.val = 0) (hL : 1 < L)
    (r : Fin (dims ℓ.castSucc)) (s : Fin (dims ℓ.succ)) :
    subAggWeights dims part Θ Θloc ℓ r s = Θloc (part ℓ.succ s) ℓ r s := by
  have hs0 : ℓ.succ.val ≠ 0 := by simp
  have hsL : ℓ.succ.val ≠ L := by simp; omega
  have hcast : ∀ j : Fin m, subGCNMask dims part j ℓ.castSucc r = 1 := fun j ↦ by
    rw [subGCNMask_def]
    simp [h0]
  refine subAggWeights_eq_of_unique_mask dims part Θ Θloc ?_ ?_
  · rw [hcast, subGCNMask_hidden dims part _ hs0 hsL s]
    simp
  · intro j hj
    rw [hcast, subGCNMask_hidden dims part _ hs0 hsL s]
    simp [hj.symm]

/-- At the hidden-to-output layer (`0 < ℓ.val` and `ℓ.val + 1 = L`), `subAggWeights` adopts the
local weight of the worker owning the input neuron `r`. -/
theorem subAggWeights_eq_output_block {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (Θloc : Fin m → ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    {ℓ : Fin L} (h0 : 0 < ℓ.val) (hL : ℓ.val + 1 = L)
    (r : Fin (dims ℓ.castSucc)) (s : Fin (dims ℓ.succ)) :
    subAggWeights dims part Θ Θloc ℓ r s = Θloc (part ℓ.castSucc r) ℓ r s := by
  have hc0 : ℓ.castSucc.val ≠ 0 := by simp [h0.ne']
  have hcL : ℓ.castSucc.val ≠ L := by simp; omega
  have hsucc : ∀ j : Fin m, subGCNMask dims part j ℓ.succ s = 1 := fun j ↦ by
    rw [subGCNMask_def]
    simp [hL]
  refine subAggWeights_eq_of_unique_mask dims part Θ Θloc ?_ ?_
  · rw [hsucc, subGCNMask_hidden dims part _ hc0 hcL r]
    simp
  · intro j hj
    rw [hsucc, subGCNMask_hidden dims part _ hc0 hcL r]
    simp [hj.symm]

end MultiLayerMaskAndAgg

/-! ### 2. One-Hidden-Layer Mask Properties and Prediction Averaging -/

section OneHiddenLayerMasks

/-- Every one-hidden-layer mask entry `maskEntry m_t j r` is either `0` or `1`. -/
theorem maskEntry_eq_zero_or_one {d₁ m : ℕ} (m_t : Fin d₁ → Fin m) (j : Fin m)
    (r : Fin d₁) :
    maskEntry m_t j r = 0 ∨ maskEntry m_t j r = 1 := by
  rw [maskEntry_def]
  split_ifs <;> simp

/-- Every entry of `maskEntry` is nonnegative. -/
theorem maskEntry_nonneg {d₁ m : ℕ} (m_t : Fin d₁ → Fin m) (j : Fin m) (r : Fin d₁) :
    0 ≤ maskEntry m_t j r := by
  rcases maskEntry_eq_zero_or_one m_t j r with h | h <;> simp [h]

/-- Every entry of `maskEntry` is at most `1`. -/
theorem maskEntry_le_one {d₁ m : ℕ} (m_t : Fin d₁ → Fin m) (j : Fin m) (r : Fin d₁) :
    maskEntry m_t j r ≤ 1 := by
  rcases maskEntry_eq_zero_or_one m_t j r with h | h <;> simp [h]

/-- Each one-hidden-layer mask entry is idempotent. -/
@[simp]
theorem maskEntry_mul_self {d₁ m : ℕ} (m_t : Fin d₁ → Fin m) (j : Fin m) (r : Fin d₁) :
    maskEntry m_t j r * maskEntry m_t j r = maskEntry m_t j r := by
  rcases maskEntry_eq_zero_or_one m_t j r with h | h <;> simp [h]

/-- Distinct subnetworks assign disjoint neuron masks: `maskEntry m_t j r * maskEntry m_t j' r = 0`
whenever `j ≠ j'`. -/
theorem maskEntry_mul_ne_zero {d₁ m : ℕ} (m_t : Fin d₁ → Fin m) {j j' : Fin m}
    (hjj : j ≠ j') (r : Fin d₁) :
    maskEntry m_t j r * maskEntry m_t j' r = 0 := by
  rw [maskEntry_def, maskEntry_def]
  by_cases h : m_t r = j <;> simp [h, hjj]

/-- Every hidden neuron is active in exactly one subnetwork: `∑ j, maskEntry m_t j r = 1`. -/
@[simp]
theorem sum_maskEntry {d₁ m : ℕ} (m_t : Fin d₁ → Fin m) (r : Fin d₁) :
    ∑ j : Fin m, maskEntry m_t j r = 1 := by
  simp_rw [maskEntry_def]
  rw [Finset.sum_ite_eq Finset.univ (m_t r)]
  simp

/-- Summing all `m` subnetwork predictions recovers the unscaled global network output
`gcnOneLayerRaw`. -/
theorem sum_subGcnPred_eq_gcnOneLayerRaw {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) (a : Fin d₁ → ℝ) (m_t : Fin d₁ → Fin m)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin m, subGcnPred G X a m_t j θ = gcnOneLayerRaw G X a θ := by
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_sum]
  ext i
  rw [Finset.sum_apply]
  change (∑ j : Fin m, subGcnPred G X a m_t j θ i) = gcnOneLayerRaw G X a θ i
  simp only [subGcnPred_apply, gcnOneLayerRaw_apply]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  calc
    ∑ j : Fin m,
        aggMatrix G i i' * maskEntry m_t j r * a r *
          Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ
      = (∑ j : Fin m, maskEntry m_t j r) *
          (aggMatrix G i i' * a r * Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = aggMatrix G i i' * a r * Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ := by
          rw [sum_maskEntry, one_mul]

/-- The scaled global prediction `gcnOneLayerPred` is the empirical average `(m : ℝ)⁻¹ • ∑ j`
of the subnetwork predictions `subGcnPred`. -/
theorem inv_card_smul_sum_subGcnPred {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) (a : Fin d₁ → ℝ) (m_t : Fin d₁ → Fin m)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    (m : ℝ)⁻¹ • ∑ j : Fin m, subGcnPred G X a m_t j θ = gcnOneLayerPred G m X a θ := by
  rw [sum_subGcnPred_eq_gcnOneLayerRaw, gcnOneLayerPred_def]

end OneHiddenLayerMasks

/-! ### 3. Trajectory and Mask-Freezing Identities -/

section TrajectoryFreezing

/-- If neuron `r` is inactive in subnetwork `j` (`maskEntry m_t j r = 0`), then its local
subgradient vanishes identically. -/
theorem gistGrad_eq_zero_of_maskEntry_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ)
    (m_t : Fin d₁ → Fin m) (j : Fin m) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (r : Fin d₁)
    (hr : maskEntry m_t j r = 0) :
    gistGrad G X y a m_t j θ r = 0 := by
  rw [gistGrad_def]
  simp [hr]

/-- If neuron `r` is inactive in subnetwork `j` (`maskEntry m_t j r = 0`), then its local
trajectory remains frozen at `θ_init r` for every local step `k`. -/
theorem gistLocalTrajectory_eq_init_of_maskEntry_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (η : ℝ)
    (m_t : Fin d₁ → Fin m) (j : Fin m) (θ_init : Fin d₁ → EuclideanSpace ℝ (Fin d))
    (r : Fin d₁) (hr : maskEntry m_t j r = 0) :
    ∀ k : ℕ, gistLocalTrajectory G X y a η m_t j θ_init k r = θ_init r
  | 0 => by rw [gistLocalTrajectory_zero]
  | k + 1 => by
      rw [gistLocalTrajectory_succ]
      dsimp only
      rw [gistGrad_eq_zero_of_maskEntry_eq_zero G X y a m_t j _ r hr, smul_zero, sub_zero,
        gistLocalTrajectory_eq_init_of_maskEntry_eq_zero G X y a η m_t j θ_init r hr k]

/-- Global synchronization updates each neuron `r` solely from the unique subnetwork `m_seq t r`
in which `r` was active during round `t`. -/
theorem gistGlobalIter_succ_eq_local {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (η : ℝ)
    (ζ : ℕ) (m_seq : ℕ → Fin d₁ → Fin m) (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (r : Fin d₁) :
    gistGlobalIter G X y a η ζ m_seq θ₀ (t + 1) r =
      gistLocalIter G X y a η ζ m_seq θ₀ t ζ (m_seq t r) r := by
  rw [gistGlobalIter_succ, gistLocalIter_def]
  dsimp only
  have hsum :
      ∑ j : Fin m,
        (gistLocalTrajectory G X y a η (m_seq t) j
            (gistGlobalIter G X y a η ζ m_seq θ₀ t) ζ r -
          gistGlobalIter G X y a η ζ m_seq θ₀ t r) =
        gistLocalTrajectory G X y a η (m_seq t) (m_seq t r)
            (gistGlobalIter G X y a η ζ m_seq θ₀ t) ζ r -
          gistGlobalIter G X y a η ζ m_seq θ₀ t r := by
    refine Finset.sum_eq_single (m_seq t r) (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    have hmask : maskEntry (m_seq t) j r = 0 := by
      rw [maskEntry_def, ite_eq_right_iff]
      exact fun h ↦ absurd h.symm hj
    rw [gistLocalTrajectory_eq_init_of_maskEntry_eq_zero G X y a η (m_seq t) j _ r hmask ζ,
      sub_self]
  rw [hsum, add_sub_cancel]

end TrajectoryFreezing

/-! ### 4. Spectral Theory and Entrywise Bounds for `aggMatrix G` -/

section AggMatrixSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact spectral shift identity relating `2 • 1 - aggMatrix G` to the normalized Laplacian
`G.normLapMatrix` plus the isolated-vertex projection. -/
theorem two_smul_one_sub_aggMatrix_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    (2 : ℝ) • (1 : Matrix V V ℝ) - aggMatrix G =
      G.normLapMatrix + Matrix.diagonal (fun v ↦ if G.degree v = 0 then (1 : ℝ) else 0) := by
  ext u v
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, aggMatrix_apply,
    Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, G.loopless.irrefl u, mul_zero, zero_mul, add_zero,
      G.normLapMatrix_apply_self]
    by_cases hdeg : G.degree u = 0 <;> simp [hdeg] <;> ring
  · by_cases hadj : G.Adj u v
    · rw [G.normLapMatrix_apply_of_adj_eq_inv_mul hadj]
      simp only [huv, ↓reduceIte, hadj, mul_one, zero_add, add_zero, mul_inv]
      ring
    · rw [G.normLapMatrix_apply_of_ne_not_adj huv hadj]
      simp [huv, hadj]

/-- Quadratic-form sum-of-squares representation for `aggMatrix G` with explicit isolated-vertex
terms. -/
theorem dotProduct_aggMatrix_mulVec_eq_half_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V → ℝ) :
    dotProduct v (aggMatrix G *ᵥ v) =
      (∑ i : V, if G.degree i = 0 then v i ^ 2 else 0) +
        2⁻¹ * ∑ i : V, ∑ j : V,
          if G.Adj i j then
            (v i / Real.sqrt (G.degree i) + v j / Real.sqrt (G.degree j)) ^ 2
          else 0 := by
  let f : V → ℝ := fun u ↦ v u / Real.sqrt (G.degree u)
  have hsingle :
      ∑ i : V, ∑ j : V, (if G.Adj i j then f i ^ 2 else 0) =
        ∑ i : V, if G.degree i = 0 then (0 : ℝ) else v i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner :
        ∑ j : V, (if G.Adj i j then f i ^ 2 else 0) = (G.degree i : ℝ) * f i ^ 2 := by
      rw [G.degree_eq_sum_if_adj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hinner]
    by_cases hdeg : G.degree i = 0
    · simp [hdeg]
    · have hpos : (0 : ℝ) < G.degree i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
      have hsq : (Real.sqrt (G.degree i)) ^ 2 = G.degree i := Real.sq_sqrt hpos.le
      simp only [hdeg, ↓reduceIte, f, div_pow, hsq]
      rw [mul_div_cancel₀ _ hpos.ne']
  have hsymm :
      ∑ i : V, ∑ j : V, (if G.Adj i j then f j ^ 2 else 0) =
        ∑ i : V, ∑ j : V, (if G.Adj i j then f i ^ 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [G.adj_comm]
  have hsplit :
      ∑ i : V, ∑ j : V, (if G.Adj i j then (f i + f j) ^ 2 else 0) =
        ∑ i : V, ∑ j : V, (if G.Adj i j then f i ^ 2 else 0) +
          ∑ i : V, ∑ j : V, (if G.Adj i j then f j ^ 2 else 0) +
          2 * ∑ i : V, ∑ j : V, (if G.Adj i j then f i * f j else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hquad :
      dotProduct v (aggMatrix G *ᵥ v) =
        (∑ i : V, v i ^ 2) + ∑ i : V, ∑ j : V, (if G.Adj i j then f i * f j else 0) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, aggMatrix_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag :
        ∑ j : V, v i * ((if i = j then (1 : ℝ) else 0) * v j) = v i ^ 2 := by
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hij; simp [hij.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hterms :
        ∑ j : V,
          v i * (((if i = j then (1 : ℝ) else 0) +
            (Real.sqrt (G.degree i))⁻¹ * (if G.Adj i j then 1 else 0) *
              (Real.sqrt (G.degree j))⁻¹) * v j) =
          (∑ j : V, v i * ((if i = j then (1 : ℝ) else 0) * v j)) +
            ∑ j : V, (if G.Adj i j then f i * f j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hadj : G.Adj i j
      · simp only [hadj, ↓reduceIte, f, div_eq_inv_mul]; ring
      · simp only [hadj, ↓reduceIte]; ring
    rw [hterms, hdiag]
  have hsum_v :
      (∑ i : V, if G.degree i = 0 then v i ^ 2 else 0) +
          (∑ i : V, if G.degree i = 0 then (0 : ℝ) else v i ^ 2) =
        ∑ i : V, v i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  change dotProduct v (aggMatrix G *ᵥ v) =
    (∑ i : V, if G.degree i = 0 then v i ^ 2 else 0) +
      2⁻¹ * ∑ i : V, ∑ j : V, (if G.Adj i j then (f i + f j) ^ 2 else 0)
  rw [hsplit, hsymm, hsingle, mul_add, mul_add, ← add_assoc]
  have htwo :
      2⁻¹ * (∑ i : V, if G.degree i = 0 then (0 : ℝ) else v i ^ 2) +
          2⁻¹ * (∑ i : V, if G.degree i = 0 then (0 : ℝ) else v i ^ 2) =
        ∑ i : V, if G.degree i = 0 then (0 : ℝ) else v i ^ 2 := by
    ring
  rw [htwo, hsum_v, hquad]
  ring

/-- The aggregation matrix `aggMatrix G` is positive semidefinite for every finite simple graph
`G`. -/
theorem posSemidef_aggMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (aggMatrix G).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_aggMatrix G) fun v ↦ ?_
  rw [star_trivial, dotProduct_aggMatrix_mulVec_eq_half_sum]
  positivity

/-- Every sorted eigenvalue of `aggMatrix G` is nonnegative. -/
theorem eigenvalues₀_aggMatrix_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    0 ≤ (isHermitian_aggMatrix G).eigenvalues₀ i :=
  Matrix.PosSemidef.eigenvalues₀_nonneg (posSemidef_aggMatrix G) i

/-- On a nonempty vertex set, the minimum eigenvalue of `aggMatrix G` is nonnegative. -/
theorem minEigenvalue_aggMatrix_nonneg [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ (isHermitian_aggMatrix G).minEigenvalue :=
  (isHermitian_aggMatrix G).posSemidef_iff_minEigenvalue_nonneg.mp (posSemidef_aggMatrix G)

/-- Under `AggMatrixNonzeroMinEig G`, the minimum eigenvalue of `aggMatrix G` is strictly positive
and `aggMatrix G` is positive definite. -/
theorem posDef_aggMatrix_of_aggMatrixNonzeroMinEig [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : AggMatrixNonzeroMinEig G) :
    (aggMatrix G).PosDef := by
  rw [aggMatrixNonzeroMinEig_iff] at h
  have hpos : 0 < (isHermitian_aggMatrix G).minEigenvalue :=
    lt_of_le_of_ne (minEigenvalue_aggMatrix_nonneg G) (Ne.symm h)
  exact (isHermitian_aggMatrix G).posDef_iff_minEigenvalue_pos.mpr hpos

/-- The shifted matrix `2 • 1 - aggMatrix G` is positive semidefinite. -/
theorem posSemidef_two_smul_one_sub_aggMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((2 : ℝ) • (1 : Matrix V V ℝ) - aggMatrix G).PosSemidef := by
  rw [two_smul_one_sub_aggMatrix_eq]
  refine G.posSemidef_normLapMatrix.add (Matrix.PosSemidef.diagonal fun v ↦ ?_)
  split_ifs <;> norm_num

/-- Universal upper Rayleigh bound `vᵀ \bar{A} v ≤ 2 vᵀ v`. -/
theorem dotProduct_aggMatrix_mulVec_le_two_mul (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V → ℝ) :
    dotProduct v (aggMatrix G *ᵥ v) ≤ 2 * dotProduct v v := by
  have h := (posSemidef_two_smul_one_sub_aggMatrix G).dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  linarith

/-- Every sorted eigenvalue of `aggMatrix G` is at most `2`. -/
theorem eigenvalues₀_aggMatrix_le_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    (isHermitian_aggMatrix G).eigenvalues₀ i ≤ 2 := by
  let j : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i
  let b := (isHermitian_aggMatrix G).eigenvectorBasis
  have hre : (isHermitian_aggMatrix G).eigenvalues₀ i =
      dotProduct (⇑(b j)) (aggMatrix G *ᵥ ⇑(b j)) := by
    have heq := (isHermitian_aggMatrix G).eigenvalues_eq j
    simp only [RCLike.re_to_real, star_trivial] at heq
    rw [← (isHermitian_aggMatrix G).eigenvalues_apply_equivOfCardEq i]
    exact heq
  have hnorm : dotProduct (⇑(b j)) (⇑(b j)) = 1 := by
    have hinner : inner ℝ (b j) (b j) = dotProduct (⇑(b j)) (⇑(b j)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [← hinner, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
  calc
    (isHermitian_aggMatrix G).eigenvalues₀ i
      = dotProduct (⇑(b j)) (aggMatrix G *ᵥ ⇑(b j)) := hre
    _ ≤ 2 * dotProduct (⇑(b j)) (⇑(b j)) := dotProduct_aggMatrix_mulVec_le_two_mul G _
    _ = 2 := by rw [hnorm, mul_one]

/-- On a nonempty vertex set, the largest eigenvalue of `aggMatrix G` is at most `2`. -/
theorem maxEigenvalue_aggMatrix_le_two [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (isHermitian_aggMatrix G).maxEigenvalue ≤ 2 := by
  rw [Matrix.IsHermitian.maxEigenvalue_def]
  exact eigenvalues₀_aggMatrix_le_two G ⟨0, Fintype.card_pos⟩

/-- The Euclidean operator norm of `aggMatrix G` is at most `2` for every finite simple graph
`G`. -/
theorem l2_opNorm_aggMatrix_le_two (G : SimpleGraph V) [DecidableRel G.Adj] :
    ‖aggMatrix G‖ ≤ 2 := by
  by_cases hV : Nonempty V
  · rw [Matrix.PosSemidef.l2_opNorm_eq_maxEigenvalue (posSemidef_aggMatrix G)]
    exact maxEigenvalue_aggMatrix_le_two G
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [Subsingleton.elim (aggMatrix G) 0, norm_zero]
    norm_num

/-- Whenever `G` has at least one edge, `λ_max(\bar{A}) = 2`, attained on `v ↦ √(deg_G(v))`. -/
theorem maxEigenvalue_aggMatrix_eq_two_of_adj [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hadj : ∃ u v : V, G.Adj u v) :
    (isHermitian_aggMatrix G).maxEigenvalue = 2 := by
  let w : V → ℝ := fun x ↦ Real.sqrt (G.degree x)
  have hdiag :
      Matrix.diagonal (fun x ↦ if G.degree x = 0 then (1 : ℝ) else 0) *ᵥ w = 0 := by
    ext x
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply, w]
    by_cases hx : G.degree x = 0 <;> simp [hx]
  have heig : aggMatrix G *ᵥ w = (2 : ℝ) • w := by
    have hzero : ((2 : ℝ) • (1 : Matrix V V ℝ) - aggMatrix G) *ᵥ w = 0 := by
      rw [two_smul_one_sub_aggMatrix_eq, Matrix.add_mulVec,
        G.normLapMatrix_mulVec_sqrtDeg_eq_zero, hdiag, add_zero]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hzero
    exact hzero.symm
  obtain ⟨u, v, huv⟩ := hadj
  have hdeg_pos : 0 < G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
  have hwu_pos : 0 < w u ^ 2 := sq_pos_of_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hdeg_pos))
  have hww_pos : 0 < dotProduct w w := by
    have hle : w u ^ 2 ≤ dotProduct w w := by
      rw [dotProduct]
      simp_rw [← sq]
      exact Finset.single_le_sum (fun x _ ↦ sq_nonneg (w x)) (Finset.mem_univ u)
    exact hwu_pos.trans_le hle
  have hge : 2 * dotProduct w w ≤ (isHermitian_aggMatrix G).maxEigenvalue * dotProduct w w := by
    have hquad := (isHermitian_aggMatrix G).dotProduct_le_maxEigenvalue_mul w
    rwa [heig, dotProduct_smul, smul_eq_mul] at hquad
  exact le_antisymm (maxEigenvalue_aggMatrix_le_two G) (le_of_mul_le_mul_right hge hww_pos)

/-- Every entry of `aggMatrix G` is nonnegative. -/
theorem aggMatrix_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    0 ≤ aggMatrix G u v := by
  rw [aggMatrix_apply]
  positivity

/-- The entrywise sum `aggSquaredL11 G = ‖\bar{A}^2‖_{1,1}` is nonnegative. -/
theorem aggSquaredL11_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ aggSquaredL11 G := by
  rw [aggSquaredL11_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (aggMatrix_nonneg G i k) (aggMatrix_nonneg G k j)

private lemma aggMatrix_symm_entry (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    aggMatrix G a b = aggMatrix G b a := by
  have hH := (isHermitian_aggMatrix G).eq
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hH
  exact congrFun (congrFun hH b) a

/-- Upper bound `‖\bar{A}^2‖_{1,1} ≤ 4 n` for a graph on `n = Fintype.card V` vertices. -/
theorem aggSquaredL11_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    aggSquaredL11 G ≤ 4 * (Fintype.card V : ℝ) := by
  let ones : V → ℝ := fun _ ↦ 1
  let onesLp : EuclideanSpace ℝ V := WithLp.toLp 2 ones
  let outLp : EuclideanSpace ℝ V := (EuclideanSpace.equiv V ℝ).symm (aggMatrix G *ᵥ onesLp.ofLp)
  have hl11_eq : aggSquaredL11 G = ‖outLp‖ ^ 2 := by
    rw [aggSquaredL11_def, EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : V, ∑ j : V, (aggMatrix G * aggMatrix G) i j
        = ∑ i : V, ∑ j : V, ∑ k : V, aggMatrix G i k * aggMatrix G k j := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.mul_apply]
      _ = ∑ i : V, ∑ k : V, ∑ j : V, aggMatrix G i k * aggMatrix G k j :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : V, ∑ i : V, ∑ j : V, aggMatrix G k i * aggMatrix G k j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun j _ ↦ ?_
            rw [aggMatrix_symm_entry G i k]
      _ = ∑ k : V, (outLp k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hcoord : outLp k = ∑ j : V, aggMatrix G k j := by
              simp [outLp, Matrix.mulVec, dotProduct, ones, onesLp]
            rw [hcoord, sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ k : V, ‖outLp k‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
  have hnorm_ones : ‖onesLp‖ ^ 2 = (Fintype.card V : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [onesLp, ones]
  have hlin : ‖outLp‖ ≤ 2 * ‖onesLp‖ :=
    (Matrix.l2_opNorm_mulVec (aggMatrix G) onesLp).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_aggMatrix_le_two G) (norm_nonneg _))
  calc
    aggSquaredL11 G
      = ‖outLp‖ ^ 2 := hl11_eq
    _ ≤ (2 * ‖onesLp‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlin 2
    _ = 4 * ‖onesLp‖ ^ 2 := by ring
    _ = 4 * (Fintype.card V : ℝ) := by rw [hnorm_ones]

end AggMatrixSpectrum

/-! ### 5. Transformed Feature Norm Bound and Non-Parallelism -/

section TransformedFeatures

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Property 1** (`\label{bounded_norm}`): under `BalancedDegree` and `DataBounded`, every
transformed node feature `\hat{x}_i` satisfies `‖\hat{x}_i‖ ≤ 1`. -/
theorem transformedFeature_norm_le_one (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V) {ε C : ℝ} {p : ℕ}
    (hbal : BalancedDegree G ε p) (hdata : DataBounded X y ε C) :
    ∀ i : V, ‖transformedFeature G X i‖ ≤ 1 := by
  obtain ⟨_, hε1, hp0, hdeg⟩ := (balancedDegree_iff G ε p).mp hbal
  obtain ⟨_, hXnorm, _, _⟩ := (dataBounded_iff X y ε C).mp hdata
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
  have h1pε : 0 < 1 + ε := by linarith
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
  have hsqrt_p : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hdeg_bounds :
      ∀ v : V,
        (1 - ε) * Real.sqrt p ≤ Real.sqrt (G.degree v) ∧
          Real.sqrt (G.degree v) ≤ (1 + ε) * Real.sqrt p := by
    intro v
    obtain ⟨hlo, hhi⟩ := hdeg v
    exact ⟨by calc
        (1 - ε) * Real.sqrt p = Real.sqrt ((1 - ε) ^ 2 * p) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1mε.le]
        _ ≤ Real.sqrt (G.degree v) := Real.sqrt_le_sqrt hlo,
      by calc
        Real.sqrt (G.degree v) ≤ Real.sqrt ((1 + ε) ^ 2 * p) := Real.sqrt_le_sqrt hhi
        _ = (1 + ε) * Real.sqrt p := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1pε.le]⟩
  have hsqrt_pos : ∀ v : V, 0 < Real.sqrt (G.degree v) := fun v ↦
    (mul_pos h1mε hsqrt_p).trans_le (hdeg_bounds v).1
  have hdeg_pos : ∀ v : V, (0 : ℝ) < G.degree v := fun v ↦
    (mul_pos (sq_pos_of_pos h1mε) hp_pos).trans_le (hdeg v).1
  intro i
  have hrow_sum : ∑ i' : V, aggMatrix G i i' ≤ 2 / (1 - ε) := by
    have hratio :
        ∀ i' : V,
          (Real.sqrt (G.degree i))⁻¹ * (Real.sqrt (G.degree i'))⁻¹ ≤
            (G.degree i : ℝ)⁻¹ * ((1 + ε) / (1 - ε)) := by
      intro i'
      have hstep1 :
          Real.sqrt (G.degree i) / Real.sqrt (G.degree i') ≤ (1 + ε) / (1 - ε) := by
        calc
          Real.sqrt (G.degree i) / Real.sqrt (G.degree i')
            ≤ ((1 + ε) * Real.sqrt p) / ((1 - ε) * Real.sqrt p) :=
              div_le_div₀ (mul_nonneg h1pε.le hsqrt_p.le) (hdeg_bounds i).2
                (mul_pos h1mε hsqrt_p) (hdeg_bounds i').1
          _ = (1 + ε) / (1 - ε) := by field_simp [hsqrt_p.ne']
      have hdiv :
          (Real.sqrt (G.degree i'))⁻¹ ≤ (Real.sqrt (G.degree i))⁻¹ * ((1 + ε) / (1 - ε)) := by
        have hstep2 :
            (Real.sqrt (G.degree i'))⁻¹ =
              (Real.sqrt (G.degree i))⁻¹ * (Real.sqrt (G.degree i) / Real.sqrt (G.degree i')) := by
          field_simp [(hsqrt_pos i).ne']
        rw [hstep2]
        exact mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr (hsqrt_pos i).le)
      calc
        (Real.sqrt (G.degree i))⁻¹ * (Real.sqrt (G.degree i'))⁻¹
          ≤ (Real.sqrt (G.degree i))⁻¹ *
              ((Real.sqrt (G.degree i))⁻¹ * ((1 + ε) / (1 - ε))) :=
            mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr (hsqrt_pos i).le)
        _ = ((Real.sqrt (G.degree i))⁻¹ * (Real.sqrt (G.degree i))⁻¹) * ((1 + ε) / (1 - ε)) := by
            ring
        _ = (G.degree i : ℝ)⁻¹ * ((1 + ε) / (1 - ε)) := by
            rw [← mul_inv, Real.mul_self_sqrt (hdeg_pos i).le]
    calc
      ∑ i' : V, aggMatrix G i i'
        = 1 + ∑ i' : V,
            (if G.Adj i i' then
              (Real.sqrt (G.degree i))⁻¹ * (Real.sqrt (G.degree i'))⁻¹
            else 0) := by
          simp_rw [aggMatrix_apply, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_ite_eq Finset.univ i]; simp
          · refine Finset.sum_congr rfl fun i' _ ↦ ?_; split_ifs <;> simp
      _ ≤ 1 + ∑ i' : V,
            (if G.Adj i i' then (G.degree i : ℝ)⁻¹ * ((1 + ε) / (1 - ε)) else 0) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun i' _ ↦ ?_)
          split_ifs
          · exact hratio i'
          · exact le_rfl
      _ = 1 + (G.degree i : ℝ) * ((G.degree i : ℝ)⁻¹ * ((1 + ε) / (1 - ε))) := by
          congr 1
          rw [G.degree_eq_sum_if_adj, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_; split_ifs <;> simp
      _ = 2 / (1 - ε) := by
          rw [← mul_assoc, mul_inv_cancel₀ (hdeg_pos i).ne', one_mul]
          field_simp [h1mε.ne']; ring
  calc
    ‖transformedFeature G X i‖
      = ‖∑ i' : V, aggMatrix G i i' • X i'‖ := by rw [transformedFeature_apply]
    _ ≤ ∑ i' : V, ‖aggMatrix G i i' • X i'‖ := norm_sum_le _ _
    _ = ∑ i' : V, aggMatrix G i i' * ‖X i'‖ := by
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (aggMatrix_nonneg G i i')]
    _ ≤ ∑ i' : V, aggMatrix G i i' * ((1 - ε) / 2) :=
        Finset.sum_le_sum fun i' _ ↦
          mul_le_mul_of_nonneg_left (hXnorm i') (aggMatrix_nonneg G i i')
    _ = (∑ i' : V, aggMatrix G i i') * ((1 - ε) / 2) := (Finset.sum_mul _ _ _).symm
    _ ≤ (2 / (1 - ε)) * ((1 - ε) / 2) :=
        mul_le_mul_of_nonneg_right hrow_sum (by positivity)
    _ = 1 := by field_simp [h1mε.ne']

/-- On a graph with at least two vertices, pairwise non-parallelism of transformed features implies
every transformed feature is nonzero. -/
theorem transformedFeature_ne_zero_of_nonParallel [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} {X : V → EuclideanSpace ℝ (Fin d)}
    (hnp : TransformedNonParallel G X) (i : V) :
    transformedFeature G X i ≠ 0 := by
  obtain ⟨j, hij⟩ := exists_ne i
  have h0 := ((nonParallel_iff _ _).mp ((transformedNonParallel_iff G X).mp hnp i j hij.symm) 0).1
  simpa using h0

/-- If `aggMatrix G` has nonzero minimum eigenvalue (`AggMatrixNonzeroMinEig G`) and the input
features `X` are linearly independent over `ℝ`, then the transformed features
`transformedFeature G X` are linearly independent over `ℝ`. -/
theorem linearIndependent_transformedFeature [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} {X : V → EuclideanSpace ℝ (Fin d)}
    (hpd : AggMatrixNonzeroMinEig G) (hlin : LinearIndependent ℝ X) :
    LinearIndependent ℝ (transformedFeature G X) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum :
      ∑ i' : V, (aggMatrix G *ᵥ c) i' • X i' = 0 := by
    calc
      ∑ i' : V, (aggMatrix G *ᵥ c) i' • X i'
        = ∑ i' : V, ∑ i : V, (aggMatrix G i' i * c i) • X i' := by
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
      _ = ∑ i : V, ∑ i' : V, (c i * aggMatrix G i i') • X i' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
            rw [aggMatrix_symm_entry G i' i, mul_comm]
      _ = ∑ i : V, c i • transformedFeature G X i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [transformedFeature_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            rw [smul_smul]
      _ = 0 := hc
  have hmul : aggMatrix G *ᵥ c = 0 := by
    ext i'
    exact (Fintype.linearIndependent_iff.mp hlin) (aggMatrix G *ᵥ c) hsum i'
  have hc0 : c = 0 :=
    (posDef_aggMatrix_of_aggMatrixNonzeroMinEig G hpd).mulVec_injective
      (by simpa only [Matrix.mulVec_zero] using hmul)
  intro i
  exact congrFun hc0 i

/-- Sufficiency criterion for **Property 2** (`\label{none-parallel}`): if `aggMatrix G` has
nonzero minimum eigenvalue and the raw features `X` are linearly independent over `ℝ`, then all
transformed features are pairwise non-parallel and nonzero. -/
theorem transformedNonParallel_of_linearIndependent [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} {X : V → EuclideanSpace ℝ (Fin d)}
    (hpd : AggMatrixNonzeroMinEig G) (hlin : LinearIndependent ℝ X) :
    TransformedNonParallel G X ∧ ∀ i : V, transformedFeature G X i ≠ 0 := by
  have hlin' := linearIndependent_transformedFeature G hpd hlin
  have hne : ∀ {a b : V}, a ≠ b → ∀ c : ℝ,
      transformedFeature G X a ≠ c • transformedFeature G X b := by
    intro a b hab c heq
    let g : V → ℝ := fun w ↦ if w = a then 1 else if w = b then -c else 0
    have hsum : ∑ w : V, g w • transformedFeature G X w = 0 := by
      rw [Finset.sum_eq_add a b hab
        (fun w _ ⟨hwa, hwb⟩ ↦ by simp [g, hwa, hwb])
        (fun h ↦ absurd (Finset.mem_univ a) h)
        (fun h ↦ absurd (Finset.mem_univ b) h)]
      simp only [g, ↓reduceIte, hab.symm, one_smul, neg_smul, heq, add_neg_cancel]
    have hga := (Fintype.linearIndependent_iff.mp hlin') g hsum a
    simp [g] at hga
  refine ⟨?_, fun i ↦ hlin'.ne_zero i⟩
  rw [transformedNonParallel_iff]
  intro u v huv
  rw [nonParallel_iff]
  intro c
  exact ⟨hne huv c, hne huv.symm c⟩

end TransformedFeatures

end Papers.arxiv_2102_10424

end

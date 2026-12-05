module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, Bubacarr Bah, "Efficient and
   Robust Mixed-Integer Optimization Methods for Training Binarized Deep Neural Networks",
   arXiv:2110.11382v2, https://arxiv.org/abs/2110.11382v2. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11382.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Iterative Data-Splitting Algorithm and Reduced MINLP

Formalization of the reduced-variable mixed-integer nonlinear program (Equation (12)) and the
iterative data-splitting algorithm (Algorithm 2) for training Binarized Deep Neural Networks
(BDNNs).

## Main declarations

- `Papers.arxiv_2110_11382.ClusterAssignment` / `clusterSet`: index-set partitions `[m] = I_1 ∪
  ⋯ ∪ I_p` encoded as maps `Fin m → Fin p`.
- `Papers.arxiv_2110_11382.IsReducedMINLPFeasible` / `reducedMINLPObjective`: constraints and
  objective of the cluster-reduced MINLP (Equation (12)).
- `Papers.arxiv_2110_11382.reducedMINLP_always_feasible`: universal feasibility for every
  partition via zero weights and thresholds.
- `Papers.arxiv_2110_11382.reducedMINLP_layerOut_eq` /
  `reducedMINLP_same_activation_in_cluster` / `reducedMINLP_objective_eq_empiricalRisk`:
  cluster-wise activation consistency and objective equivalence with `bdnnEmpiricalRisk`.
- `Papers.arxiv_2110_11382.reducedMINLP_singleton_equiv`: equivalence with the full MINLP for
  the singleton partition `π = id`.
- `Papers.arxiv_2110_11382.DataSplittingState` / `dataSplittingEpoch` / `runDataSplitting`:
  formalization of Algorithm 2 and its `O(K(T + 1))` variable complexity and activation
  consistency guarantees.

## Source correspondence

- `main_paper.tex`, Section 2.3, Equation (12), and Algorithm 2 (`arXiv:2110.11382v2`).
-/

namespace Papers.arxiv_2110_11382

open scoped Matrix

public section

/-! ### Cluster Assignments and Index Set Partitions -/

/-- A partition `[m] = I_1 ∪ ⋯ ∪ I_p` of sample indices represented by assigning each sample
`i : Fin m` to a cluster index `π i : Fin p`. -/
abbrev ClusterAssignment (m p : ℕ) := Fin m → Fin p

/-- The index subset `I_j = {i : Fin m | π i = j}` associated with cluster `j : Fin p`. -/
def clusterSet {m p : ℕ} (π : ClusterAssignment m p) (j : Fin p) : Set (Fin m) :=
  {i | π i = j}

lemma clusterSet_def {m p : ℕ} (π : ClusterAssignment m p) (j : Fin p) :
    clusterSet π j = {i | π i = j} := by
  ext i; simp [clusterSet]

@[simp]
lemma mem_clusterSet {m p : ℕ} (π : ClusterAssignment m p) (j : Fin p) (i : Fin m) :
    i ∈ clusterSet π j ↔ π i = j := by
  simp [clusterSet]

/-- Distinct clusters in a `ClusterAssignment` have pairwise disjoint index sets. -/
theorem clusterSet_pairwiseDisjoint {m p : ℕ} (π : ClusterAssignment m p) :
    Set.PairwiseDisjoint Set.univ (clusterSet π) := by
  intro j₁ _ j₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_clusterSet] at hi₁ hi₂
  exact hne (hi₁.symm.trans hi₂)

/-- The cluster index sets `I_j` cover all sample indices `Fin m`. -/
theorem iUnion_clusterSet {m p : ℕ} (π : ClusterAssignment m p) :
    (⋃ j : Fin p, clusterSet π j) = Set.univ := by
  ext i; simp

/-- Finite set of sample indices belonging to cluster `j : Fin p`. -/
def clusterFinset {m p : ℕ} (π : ClusterAssignment m p) (j : Fin p) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ π i = j)

@[simp]
lemma mem_clusterFinset {m p : ℕ} (π : ClusterAssignment m p) (j : Fin p) (i : Fin m) :
    i ∈ clusterFinset π j ↔ π i = j := by
  simp [clusterFinset]

/-! ### Reduced MINLP Formulation (Equation (12)) -/

/-- Feasibility predicate for the cluster-reduced MINLP (Equation (12)), where all samples in
cluster `I_j` share binary activation vectors `uCluster j k ∈ {0, 1}^{d_k}`. -/
def IsReducedMINLPFeasible {K m p : ℕ} {d : Fin (K + 1) → ℕ}
    (M₁ : ℝ) (M_hidden : Fin K → ℝ) (π : ClusterAssignment m p)
    (x : Fin m → Fin (d 0) → ℝ) (P : BDNNParams K d)
    (uCluster : Fin p → (k : Fin K) → Fin (d k.succ) → ℝ) : Prop :=
  IsUnitBoxParams P ∧
  (∀ (j : Fin p) (k : Fin K), IsBinaryVec (uCluster j k)) ∧
  (∀ (hK : 0 < K) (j : Fin p) (i : Fin m), π i = j → ∀ r : Fin (d (⟨0, hK⟩ : Fin K).succ),
    (P.W ⟨0, hK⟩ *ᵥ x i) r < M₁ * uCluster j ⟨0, hK⟩ r + P.lam ⟨0, hK⟩ ∧
    M₁ * (uCluster j ⟨0, hK⟩ r - 1) + P.lam ⟨0, hK⟩ ≤ (P.W ⟨0, hK⟩ *ᵥ x i) r) ∧
  (∀ (k' : ℕ) (hk : k' + 1 < K) (j : Fin p) (r : Fin (d (⟨k' + 1, hk⟩ : Fin K).succ)),
    (P.W ⟨k' + 1, hk⟩ *ᵥ uCluster j ⟨k', Nat.lt_of_succ_lt hk⟩) r <
      M_hidden ⟨k' + 1, hk⟩ * uCluster j ⟨k' + 1, hk⟩ r + P.lam ⟨k' + 1, hk⟩ ∧
    M_hidden ⟨k' + 1, hk⟩ * (uCluster j ⟨k' + 1, hk⟩ r - 1) + P.lam ⟨k' + 1, hk⟩ ≤
      (P.W ⟨k' + 1, hk⟩ *ᵥ uCluster j ⟨k', Nat.lt_of_succ_lt hk⟩) r)

lemma isReducedMINLPFeasible_def {K m p : ℕ} {d : Fin (K + 1) → ℕ}
    (M₁ : ℝ) (M_hidden : Fin K → ℝ) (π : ClusterAssignment m p)
    (x : Fin m → Fin (d 0) → ℝ) (P : BDNNParams K d)
    (uCluster : Fin p → (k : Fin K) → Fin (d k.succ) → ℝ) :
    IsReducedMINLPFeasible M₁ M_hidden π x P uCluster ↔
      IsUnitBoxParams P ∧
      (∀ (j : Fin p) (k : Fin K), IsBinaryVec (uCluster j k)) ∧
      (∀ (hK : 0 < K) (j : Fin p) (i : Fin m), π i = j → ∀ r : Fin (d (⟨0, hK⟩ : Fin K).succ),
        (P.W ⟨0, hK⟩ *ᵥ x i) r < M₁ * uCluster j ⟨0, hK⟩ r + P.lam ⟨0, hK⟩ ∧
        M₁ * (uCluster j ⟨0, hK⟩ r - 1) + P.lam ⟨0, hK⟩ ≤ (P.W ⟨0, hK⟩ *ᵥ x i) r) ∧
      (∀ (k' : ℕ) (hk : k' + 1 < K) (j : Fin p) (r : Fin (d (⟨k' + 1, hk⟩ : Fin K).succ)),
        (P.W ⟨k' + 1, hk⟩ *ᵥ uCluster j ⟨k', Nat.lt_of_succ_lt hk⟩) r <
          M_hidden ⟨k' + 1, hk⟩ * uCluster j ⟨k' + 1, hk⟩ r + P.lam ⟨k' + 1, hk⟩ ∧
        M_hidden ⟨k' + 1, hk⟩ * (uCluster j ⟨k' + 1, hk⟩ r - 1) + P.lam ⟨k' + 1, hk⟩ ≤
          (P.W ⟨k' + 1, hk⟩ *ᵥ uCluster j ⟨k', Nat.lt_of_succ_lt hk⟩) r) :=
  Iff.rfl

/-- Output-layer activation vector `u^{I_j, K} ∈ ℝ^{d_K}` associated with cluster `j : Fin p`. -/
noncomputable def clusterLastOutput {K p : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (uCluster : Fin p → (k : Fin K) → Fin (d k.succ) → ℝ) (j : Fin p) :
    Fin (d (Fin.last K)) → ℝ :=
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hlast : (⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ : Fin K).succ = Fin.last K := by
    ext; simp [Nat.sub_add_cancel hK]
  hlast ▸ uCluster j ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩

/-- If cluster `j`'s activation variables agree with `bdnnLayerOut P x`, then `clusterLastOutput`
equals `bdnnEval P x`. -/
theorem clusterLastOutput_eq_bdnnEval {K p : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (P : BDNNParams K d) (x : Fin (d 0) → ℝ)
    (uCluster : Fin p → (k : Fin K) → Fin (d k.succ) → ℝ) (j : Fin p)
    (hu : ∀ k : Fin K, bdnnLayerOut P x k = uCluster j k) :
    clusterLastOutput uCluster j = bdnnEval P x := by
  simp only [clusterLastOutput, bdnnEval_def]
  congr 1
  exact (hu _).symm

/-- Objective function `∑_{j=1}^p ∑_{i ∈ I_j} ℓ(y^i, u^{I_j, K})` of the cluster-reduced MINLP
(Equation (12)). -/
noncomputable def reducedMINLPObjective {K m p : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (π : ClusterAssignment m p)
    (y : Fin m → Bool) (uCluster : Fin p → (k : Fin K) → Fin (d k.succ) → ℝ) : ℝ :=
  ∑ j : Fin p, ∑ i ∈ Finset.univ.filter (fun i ↦ π i = j),
    ℓ (y i) (clusterLastOutput uCluster j)

lemma reducedMINLPObjective_def {K m p : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (π : ClusterAssignment m p)
    (y : Fin m → Bool) (uCluster : Fin p → (k : Fin K) → Fin (d k.succ) → ℝ) :
    reducedMINLPObjective ℓ π y uCluster =
      ∑ j : Fin p, ∑ i ∈ Finset.univ.filter (fun i ↦ π i = j),
        ℓ (y i) (clusterLastOutput uCluster j) := by
  simp [reducedMINLPObjective]

/-- Reindexing the double cluster sum in `reducedMINLPObjective` yields a single sum over all
samples `i : Fin m`. -/
theorem reducedMINLPObjective_eq_sum {K m p : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (π : ClusterAssignment m p)
    (y : Fin m → Bool) (uCluster : Fin p → (k : Fin K) → Fin (d k.succ) → ℝ) :
    reducedMINLPObjective ℓ π y uCluster =
      ∑ i : Fin m, ℓ (y i) (clusterLastOutput uCluster (π i)) := by
  rw [reducedMINLPObjective_def]
  have hcongr :
      (∑ j : Fin p, ∑ i ∈ clusterFinset π j, ℓ (y i) (clusterLastOutput uCluster j)) =
      ∑ j : Fin p, ∑ i ∈ clusterFinset π j, ℓ (y i) (clusterLastOutput uCluster (π i)) := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mem_clusterFinset] at hi
    rw [hi]
  change (∑ j : Fin p, ∑ i ∈ clusterFinset π j, ℓ (y i) (clusterLastOutput uCluster j)) = _
  rw [hcongr]
  simp only [clusterFinset]
  exact Finset.sum_fiberwise_of_maps_to
    (f := fun i ↦ ℓ (y i) (clusterLastOutput uCluster (π i)))
    (g := π) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)

/-! ### Universal Feasibility, Activation Consistency, and Singleton Equivalence -/

/-- Network parameters with all weight matrices and activation thresholds set to `0`. -/
def zeroBDNNParams (K : ℕ) (d : Fin (K + 1) → ℕ) : BDNNParams K d :=
  ⟨fun _ ↦ 0, fun _ ↦ 0⟩

@[simp]
lemma zeroBDNNParams_W (K : ℕ) (d : Fin (K + 1) → ℕ) (k : Fin K) :
    (zeroBDNNParams K d).W k = 0 := by simp [zeroBDNNParams]

@[simp]
lemma zeroBDNNParams_lam (K : ℕ) (d : Fin (K + 1) → ℕ) (k : Fin K) :
    (zeroBDNNParams K d).lam k = 0 := by simp [zeroBDNNParams]

lemma isUnitBoxParams_zeroBDNNParams (K : ℕ) (d : Fin (K + 1) → ℕ) :
    IsUnitBoxParams (zeroBDNNParams K d) := by
  rw [isUnitBoxParams_def]
  refine ⟨fun k j l ↦ ?_, fun k ↦ ?_⟩ <;> simp

/-- Cluster activation assignment setting every neuron in every cluster and layer to `1`. -/
def allOnesClusterU (p K : ℕ) (d : Fin (K + 1) → ℕ) :
    Fin p → (k : Fin K) → Fin (d k.succ) → ℝ :=
  fun _ _ _ ↦ 1

lemma allOnesClusterU_def (p K : ℕ) (d : Fin (K + 1) → ℕ) :
    allOnesClusterU p K d = fun _ _ _ ↦ 1 := by
  ext j k r; simp [allOnesClusterU]

@[simp]
lemma allOnesClusterU_apply (p K : ℕ) (d : Fin (K + 1) → ℕ) (j : Fin p) (k : Fin K)
    (r : Fin (d k.succ)) : allOnesClusterU p K d j k r = 1 := by
  simp [allOnesClusterU]

/-- **Universal Feasibility**: for every partition `π : ClusterAssignment m p`, dataset `x`, and
positive Big-M constants `M₁ > 0` and `M_hidden k > 0`, the cluster-reduced MINLP (Equation (12))
is feasible by setting all weights and thresholds to `0` and all cluster activations to `1`. -/
theorem reducedMINLP_always_feasible {K m p : ℕ} {d : Fin (K + 1) → ℕ}
    {M₁ : ℝ} {M_hidden : Fin K → ℝ} (hM₁ : 0 < M₁) (hMh : ∀ k : Fin K, 0 < M_hidden k)
    (π : ClusterAssignment m p) (x : Fin m → Fin (d 0) → ℝ) :
    IsReducedMINLPFeasible M₁ M_hidden π x (zeroBDNNParams K d) (allOnesClusterU p K d) := by
  rw [isReducedMINLPFeasible_def]
  refine ⟨isUnitBoxParams_zeroBDNNParams K d, ?_, ?_, ?_⟩
  · intro j k
    rw [allOnesClusterU_def]
    exact isBinaryVec_one _
  · intro hK j i _ r
    have hd : d (⟨0, hK⟩ : Fin K).castSucc = d 0 := congrArg d (Fin.ext rfl)
    have hzero : ((zeroBDNNParams K d).W ⟨0, hK⟩ *ᵥ x i) r = 0 := by
      rw [zeroBDNNParams_W]
      exact congrFun (Matrix.zero_mulVec (hd ▸ x i)) r
    rw [hzero]
    simp only [allOnesClusterU_apply, mul_one, zeroBDNNParams_lam, add_zero, sub_self, mul_zero,
      le_refl, and_true]
    exact hM₁
  · intro k' hk j r
    have hd : d (⟨k' + 1, hk⟩ : Fin K).castSucc =
        d (⟨k', Nat.lt_of_succ_lt hk⟩ : Fin K).succ :=
      congrArg d (Fin.ext rfl)
    have hzero :
        ((zeroBDNNParams K d).W ⟨k' + 1, hk⟩ *ᵥ
          allOnesClusterU p K d j ⟨k', Nat.lt_of_succ_lt hk⟩) r = 0 := by
      rw [zeroBDNNParams_W]
      exact congrFun
        (Matrix.zero_mulVec (hd ▸ allOnesClusterU p K d j ⟨k', Nat.lt_of_succ_lt hk⟩)) r
    rw [hzero]
    simp only [allOnesClusterU_apply, mul_one, zeroBDNNParams_lam, add_zero, sub_self, mul_zero,
      le_refl, and_true]
    exact hMh ⟨k' + 1, hk⟩

private lemma stepAct_eq_of_bigM {M lam α u : ℝ} (hu : IsBinary u)
    (hlt : α < M * u + lam) (hle : M * (u - 1) + lam ≤ α) :
    stepAct lam α = u := by
  rw [isBinary_def] at hu
  rcases hu with rfl | rfl
  · simp only [mul_zero, zero_add] at hlt; simp [hlt]
  · simp only [sub_self, mul_zero, zero_add] at hle; simp [hle]

private lemma bdnnLayerStep_zero_apply {K : ℕ} {d : Fin (K + 1) → ℕ}
    (P : BDNNParams K d) (x : Fin (d 0) → ℝ) (hk : 0 < K)
    (r : Fin (d (⟨0, hk⟩ : Fin K).succ)) :
    bdnnLayerStep (P.W ⟨0, hk⟩) (P.lam ⟨0, hk⟩) x r =
      stepAct (P.lam ⟨0, hk⟩) ((P.W ⟨0, hk⟩ *ᵥ x) r) := by
  have hd : d (⟨0, hk⟩ : Fin K).castSucc = d 0 := congrArg d (Fin.ext rfl)
  exact bdnnLayerStep_apply (P.W ⟨0, hk⟩) (P.lam ⟨0, hk⟩) (hd ▸ x) r

private lemma bdnnLayerStep_succ_apply {K : ℕ} {d : Fin (K + 1) → ℕ}
    (P : BDNNParams K d) (k' : ℕ) (hk : k' + 1 < K)
    (u : Fin (d (⟨k', Nat.lt_of_succ_lt hk⟩ : Fin K).succ) → ℝ)
    (r : Fin (d (⟨k' + 1, hk⟩ : Fin K).succ)) :
    bdnnLayerStep (P.W ⟨k' + 1, hk⟩) (P.lam ⟨k' + 1, hk⟩) u r =
      stepAct (P.lam ⟨k' + 1, hk⟩) ((P.W ⟨k' + 1, hk⟩ *ᵥ u) r) := by
  have hd : d (⟨k' + 1, hk⟩ : Fin K).castSucc =
      d (⟨k', Nat.lt_of_succ_lt hk⟩ : Fin K).succ :=
    congrArg d (Fin.ext rfl)
  exact bdnnLayerStep_apply (P.W ⟨k' + 1, hk⟩) (P.lam ⟨k' + 1, hk⟩) (hd ▸ u) r

/-- Any feasible solution `(P, uCluster)` of `IsReducedMINLPFeasible` forces every sample
`i : Fin m` to realize its assigned cluster's activation vector `uCluster (π i) k` at every layer
`k : Fin K`. -/
theorem reducedMINLP_layerOut_eq {K m p : ℕ} {d : Fin (K + 1) → ℕ}
    (M₁ : ℝ) (M_hidden : Fin K → ℝ)
    {π : ClusterAssignment m p} {x : Fin m → Fin (d 0) → ℝ} {P : BDNNParams K d}
    {uCluster : Fin p → (k : Fin K) → Fin (d k.succ) → ℝ}
    (hfeas : IsReducedMINLPFeasible M₁ M_hidden π x P uCluster)
    (i : Fin m) (k : Fin K) :
    bdnnLayerOut P (x i) k = uCluster (π i) k := by
  rw [isReducedMINLPFeasible_def] at hfeas
  rcases hfeas with ⟨_, hbin, hfirst, hhidden⟩
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
      ext r
      rw [bdnnLayerOut_zero, bdnnLayerStep_zero_apply]
      obtain ⟨hlt, hle⟩ := hfirst hk (π i) i rfl r
      exact stepAct_eq_of_bigM ((isBinaryVec_def _).mp (hbin (π i) ⟨0, hk⟩) r) hlt hle
  | succ k' ih =>
      ext r
      rw [bdnnLayerOut_succ, ih (Nat.lt_of_succ_lt hk), bdnnLayerStep_succ_apply]
      obtain ⟨hlt, hle⟩ := hhidden k' hk (π i) r
      exact stepAct_eq_of_bigM ((isBinaryVec_def _).mp (hbin (π i) ⟨k' + 1, hk⟩) r) hlt hle

/-- Samples assigned to the same cluster (`π i₁ = π i₂`) follow identical activation patterns
at every layer under any feasible solution of the reduced MINLP. -/
theorem reducedMINLP_same_activation_in_cluster {K m p : ℕ} {d : Fin (K + 1) → ℕ}
    (M₁ : ℝ) (M_hidden : Fin K → ℝ)
    {π : ClusterAssignment m p} {x : Fin m → Fin (d 0) → ℝ} {P : BDNNParams K d}
    {uCluster : Fin p → (k : Fin K) → Fin (d k.succ) → ℝ}
    (hfeas : IsReducedMINLPFeasible M₁ M_hidden π x P uCluster)
    {i₁ i₂ : Fin m} (hcluster : π i₁ = π i₂) (k : Fin K) :
    bdnnLayerOut P (x i₁) k = bdnnLayerOut P (x i₂) k := by
  rw [reducedMINLP_layerOut_eq M₁ M_hidden hfeas i₁ k,
    reducedMINLP_layerOut_eq M₁ M_hidden hfeas i₂ k, hcluster]

/-- On any feasible point of Equation (12), the reduced MINLP objective equals the true empirical
risk `bdnnEmpiricalRisk ℓ x y P`. -/
theorem reducedMINLP_objective_eq_empiricalRisk {K m p : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (M₁ : ℝ) (M_hidden : Fin K → ℝ)
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ)
    {π : ClusterAssignment m p} {x : Fin m → Fin (d 0) → ℝ} {y : Fin m → Bool}
    {P : BDNNParams K d} {uCluster : Fin p → (k : Fin K) → Fin (d k.succ) → ℝ}
    (hfeas : IsReducedMINLPFeasible M₁ M_hidden π x P uCluster) :
    reducedMINLPObjective ℓ π y uCluster = bdnnEmpiricalRisk ℓ x y P := by
  rw [reducedMINLPObjective_eq_sum, bdnnEmpiricalRisk_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [clusterLastOutput_eq_bdnnEval P (x i) uCluster (π i)
    (reducedMINLP_layerOut_eq M₁ M_hidden hfeas i)]

/-- Feasibility predicate for the full per-sample MINLP formulation (Equations (6)–(11)). -/
def IsFullMINLPFeasible {K m : ℕ} {d : Fin (K + 1) → ℕ}
    (M₁ : ℝ) (M_hidden : Fin K → ℝ) (x : Fin m → Fin (d 0) → ℝ)
    (P : BDNNParams K d) (u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ) : Prop :=
  IsUnitBoxParams P ∧
  (∀ (i : Fin m) (k : Fin K), IsBinaryVec (u i k)) ∧
  (∀ (hK : 0 < K) (i : Fin m) (r : Fin (d (⟨0, hK⟩ : Fin K).succ)),
    (P.W ⟨0, hK⟩ *ᵥ x i) r < M₁ * u i ⟨0, hK⟩ r + P.lam ⟨0, hK⟩ ∧
    M₁ * (u i ⟨0, hK⟩ r - 1) + P.lam ⟨0, hK⟩ ≤ (P.W ⟨0, hK⟩ *ᵥ x i) r) ∧
  (∀ (k' : ℕ) (hk : k' + 1 < K) (i : Fin m) (r : Fin (d (⟨k' + 1, hk⟩ : Fin K).succ)),
    (P.W ⟨k' + 1, hk⟩ *ᵥ u i ⟨k', Nat.lt_of_succ_lt hk⟩) r <
      M_hidden ⟨k' + 1, hk⟩ * u i ⟨k' + 1, hk⟩ r + P.lam ⟨k' + 1, hk⟩ ∧
    M_hidden ⟨k' + 1, hk⟩ * (u i ⟨k' + 1, hk⟩ r - 1) + P.lam ⟨k' + 1, hk⟩ ≤
      (P.W ⟨k' + 1, hk⟩ *ᵥ u i ⟨k', Nat.lt_of_succ_lt hk⟩) r)

/-- **Singleton Partition Equivalence**: when `p = m` and `π = id : Fin m → Fin m` (each sample
forms its own singleton cluster), `IsReducedMINLPFeasible` is equivalent to
`IsFullMINLPFeasible`. -/
theorem reducedMINLP_singleton_equiv {K m : ℕ} {d : Fin (K + 1) → ℕ}
    (M₁ : ℝ) (M_hidden : Fin K → ℝ) (x : Fin m → Fin (d 0) → ℝ)
    (P : BDNNParams K d) (u : Fin m → (k : Fin K) → Fin (d k.succ) → ℝ) :
    IsReducedMINLPFeasible M₁ M_hidden (id : ClusterAssignment m m) x P u ↔
      IsFullMINLPFeasible M₁ M_hidden x P u := by
  simp [IsReducedMINLPFeasible, IsFullMINLPFeasible]

/-! ### Iterative Data-Splitting Algorithm (Algorithm 2) -/

/-- Total loss `∑_{i ∈ I_j} ℓ(y^i, u^{I_j, K})` incurred by cluster `j : Fin p`. -/
noncomputable def clusterLoss {K m p : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (π : ClusterAssignment m p)
    (y : Fin m → Bool) (uCluster : Fin p → (k : Fin K) → Fin (d k.succ) → ℝ)
    (j : Fin p) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ π i = j), ℓ (y i) (clusterLastOutput uCluster j)

private lemma exists_max_fin {p : ℕ} (hp : 0 < p) (f : Fin p → ℝ) :
    ∃ j₀ : Fin p, ∀ j : Fin p, f j ≤ f j₀ := by
  induction p with
  | zero => exact (Nat.not_lt_zero 0 hp).elim
  | succ p ih =>
      rcases eq_or_ne p 0 with rfl | hp'
      · exact ⟨0, fun j ↦ by rw [Fin.eq_zero j]⟩
      · obtain ⟨j₀, hj₀⟩ := ih (Nat.pos_of_ne_zero hp') (fun j ↦ f j.castSucc)
        by_cases hlast : f j₀.castSucc ≤ f (Fin.last p)
        · exact ⟨Fin.last p, fun j ↦ Fin.lastCases le_rfl (fun k ↦ (hj₀ k).trans hlast) j⟩
        · exact ⟨j₀.castSucc, fun j ↦ Fin.lastCases (le_of_not_ge hlast) (fun k ↦ hj₀ k) j⟩

/-- Cluster index `j_max ∈ argmax_{j : Fin p} clusterLoss` selected for splitting in
Algorithm 2. -/
noncomputable def maxLossCluster {K m p : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (π : ClusterAssignment m p)
    (y : Fin m → Bool) (uCluster : Fin p → (k : Fin K) → Fin (d k.succ) → ℝ)
    (hp : 0 < p) : Fin p :=
  Classical.choose (exists_max_fin hp (clusterLoss ℓ π y uCluster))

/-- Maximality guarantee of `maxLossCluster` over all clusters `j : Fin p`. -/
theorem maxLossCluster_spec {K m p : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (π : ClusterAssignment m p)
    (y : Fin m → Bool) (uCluster : Fin p → (k : Fin K) → Fin (d k.succ) → ℝ)
    (hp : 0 < p) (j : Fin p) :
    clusterLoss ℓ π y uCluster j ≤
      clusterLoss ℓ π y uCluster (maxLossCluster ℓ π y uCluster hp) :=
  Classical.choose_spec (exists_max_fin hp (clusterLoss ℓ π y uCluster)) j

/-- Refine a `p`-cluster partition `π` into a `(p + 1)`-cluster partition by splitting cluster
`j_max` according to the binary assignment `goRight : Fin m → Bool`: points in `j_max` with
`goRight i = false` stay in `j_max.castSucc`, while points in `j_max` with `goRight i = true` move
to the new cluster `Fin.last p`. -/
def splitClusterAssignment {m p : ℕ} (π : ClusterAssignment m p) (j_max : Fin p)
    (goRight : Fin m → Bool) : ClusterAssignment m (p + 1) :=
  fun i ↦ if π i = j_max ∧ goRight i = true then Fin.last p else (π i).castSucc

lemma splitClusterAssignment_def {m p : ℕ} (π : ClusterAssignment m p) (j_max : Fin p)
    (goRight : Fin m → Bool) :
    splitClusterAssignment π j_max goRight =
      fun i ↦ if π i = j_max ∧ goRight i = true then Fin.last p else (π i).castSucc := by
  ext i; simp [splitClusterAssignment]

/-- Splitting a cluster produces a strict refinement: any two samples in the same cluster after
splitting already belonged to the same cluster before splitting. -/
theorem splitClusterAssignment_refines {m p : ℕ} (π : ClusterAssignment m p) (j_max : Fin p)
    (goRight : Fin m → Bool) {i₁ i₂ : Fin m}
    (h : splitClusterAssignment π j_max goRight i₁ = splitClusterAssignment π j_max goRight i₂) :
    π i₁ = π i₂ := by
  rw [splitClusterAssignment_def] at h
  dsimp only at h
  split_ifs at h with h₁ h₂ h₂
  · exact h₁.1.trans h₂.1.symm
  · exact (Fin.castSucc_ne_last (π i₂) h.symm).elim
  · exact (Fin.castSucc_ne_last (π i₁) h).elim
  · exact Fin.castSucc_inj.mp h

/-- A reduced-MINLP solver returning feasible `(P, uCluster)` pairs for every cluster assignment
`π : ClusterAssignment m p`. By `reducedMINLP_always_feasible`, this type is always inhabited when
`M₁ > 0` and `∀ k, 0 < M_hidden k`. -/
abbrev ReducedMINLPSolver {K m : ℕ} {d : Fin (K + 1) → ℕ}
    (M₁ : ℝ) (M_hidden : Fin K → ℝ) (x : Fin m → Fin (d 0) → ℝ) :=
  ∀ {p : ℕ} (π : ClusterAssignment m p),
    { sol : BDNNParams K d × (Fin p → (k : Fin K) → Fin (d k.succ) → ℝ) //
      IsReducedMINLPFeasible M₁ M_hidden π x sol.1 sol.2 }

/-- Constructive baseline reduced-MINLP solver built from `reducedMINLP_always_feasible`. -/
def trivialReducedMINLPSolver {K m : ℕ} {d : Fin (K + 1) → ℕ}
    {M₁ : ℝ} {M_hidden : Fin K → ℝ} (hM₁ : 0 < M₁) (hMh : ∀ k : Fin K, 0 < M_hidden k)
    (x : Fin m → Fin (d 0) → ℝ) : ReducedMINLPSolver M₁ M_hidden x :=
  fun {p} π ↦ ⟨(zeroBDNNParams K d, allOnesClusterU p K d),
    reducedMINLP_always_feasible hM₁ hMh π x⟩

/-- State maintained across iterations of the Iterative Data-Splitting Algorithm (Algorithm 2). -/
structure DataSplittingState {K m : ℕ} {d : Fin (K + 1) → ℕ}
    (M₁ : ℝ) (M_hidden : Fin K → ℝ) (x : Fin m → Fin (d 0) → ℝ) where
  /-- Current number of clusters `p ≥ 1`. -/
  numClusters : ℕ
  /-- Positivity of `numClusters`. -/
  posClusters : 0 < numClusters
  /-- Current assignment of samples to the `numClusters` clusters. -/
  assignment : ClusterAssignment m numClusters
  /-- Current BDNN parameters `(W, λ)`. -/
  params : BDNNParams K d
  /-- Current cluster-level binary activation variables `u^{I_j, k}`. -/
  clusterAct : Fin numClusters → (k : Fin K) → Fin (d k.succ) → ℝ
  /-- Feasibility of `(params, clusterAct)` in the reduced MINLP for `assignment`. -/
  feasible : IsReducedMINLPFeasible M₁ M_hidden assignment x params clusterAct

/-- Initial state (`t = 0`, before the first split) with the trivial single-cluster partition
`I = {[m]}` (`p = 1`, `π = fun _ ↦ 0`). -/
def initialDataSplittingState {K m : ℕ} {d : Fin (K + 1) → ℕ}
    {M₁ : ℝ} {M_hidden : Fin K → ℝ} {x : Fin m → Fin (d 0) → ℝ}
    (solver : ReducedMINLPSolver M₁ M_hidden x) :
    DataSplittingState M₁ M_hidden x :=
  let π₀ : ClusterAssignment m 1 := fun _ ↦ 0
  let sol := solver π₀
  { numClusters := 1
    posClusters := Nat.zero_lt_one
    assignment := π₀
    params := sol.1.1
    clusterAct := sol.1.2
    feasible := sol.2 }

/-- Single epoch of Algorithm 2: select the highest-loss cluster `j_max`, split it into two
sub-clusters using `splitRule`, and solve the reduced MINLP on the refined `(p + 1)`-cluster
partition. -/
noncomputable def dataSplittingEpoch {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    {M₁ : ℝ} {M_hidden : Fin K → ℝ} {x : Fin m → Fin (d 0) → ℝ}
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (y : Fin m → Bool)
    (splitRule : (p : ℕ) → ClusterAssignment m p → Fin p → (Fin m → Bool))
    (solver : ReducedMINLPSolver M₁ M_hidden x)
    (s : DataSplittingState M₁ M_hidden x) :
    DataSplittingState M₁ M_hidden x :=
  let j_max := maxLossCluster ℓ s.assignment y s.clusterAct s.posClusters
  let π' := splitClusterAssignment s.assignment j_max
    (splitRule s.numClusters s.assignment j_max)
  let sol := solver π'
  { numClusters := s.numClusters + 1
    posClusters := Nat.succ_pos s.numClusters
    assignment := π'
    params := sol.1.1
    clusterAct := sol.1.2
    feasible := sol.2 }

/-- Run `T` epochs of the Iterative Data-Splitting Algorithm (Algorithm 2) starting from the
trivial single-cluster partition `I = {[m]}`. -/
noncomputable def runDataSplitting {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    {M₁ : ℝ} {M_hidden : Fin K → ℝ} {x : Fin m → Fin (d 0) → ℝ}
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (y : Fin m → Bool)
    (splitRule : (p : ℕ) → ClusterAssignment m p → Fin p → (Fin m → Bool))
    (solver : ReducedMINLPSolver M₁ M_hidden x) :
    ℕ → DataSplittingState M₁ M_hidden x
  | 0 => initialDataSplittingState solver
  | T + 1 => dataSplittingEpoch ℓ y splitRule solver (runDataSplitting ℓ y splitRule solver T)

/-- After `T` epochs of Algorithm 2, the partition consists of `T + 1` clusters. -/
theorem runDataSplitting_numClusters {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    {M₁ : ℝ} {M_hidden : Fin K → ℝ} {x : Fin m → Fin (d 0) → ℝ}
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (y : Fin m → Bool)
    (splitRule : (p : ℕ) → ClusterAssignment m p → Fin p → (Fin m → Bool))
    (solver : ReducedMINLPSolver M₁ M_hidden x) (T : ℕ) :
    (runDataSplitting ℓ y splitRule solver T).numClusters = T + 1 := by
  induction T with
  | zero => rfl
  | succ T ih => simp [runDataSplitting, dataSplittingEpoch, ih]

/-- Every epoch `T` of Algorithm 2 produces a valid BDNN whose forward activations agree with
`clusterAct` for every sample `i : Fin m` and layer `k : Fin K`. -/
theorem runDataSplitting_layerOut_eq {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (M₁ : ℝ) (M_hidden : Fin K → ℝ) {x : Fin m → Fin (d 0) → ℝ}
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (y : Fin m → Bool)
    (splitRule : (p : ℕ) → ClusterAssignment m p → Fin p → (Fin m → Bool))
    (solver : ReducedMINLPSolver M₁ M_hidden x) (T : ℕ) (i : Fin m) (k : Fin K) :
    let s := runDataSplitting ℓ y splitRule solver T
    bdnnLayerOut s.params (x i) k = s.clusterAct (s.assignment i) k :=
  reducedMINLP_layerOut_eq M₁ M_hidden (runDataSplitting ℓ y splitRule solver T).feasible i k

/-- Any two samples placed in the same cluster after `T` epochs follow identical activation
patterns across all `K` layers. -/
theorem runDataSplitting_same_activation_in_cluster {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (M₁ : ℝ) (M_hidden : Fin K → ℝ) {x : Fin m → Fin (d 0) → ℝ}
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (y : Fin m → Bool)
    (splitRule : (p : ℕ) → ClusterAssignment m p → Fin p → (Fin m → Bool))
    (solver : ReducedMINLPSolver M₁ M_hidden x) (T : ℕ) {i₁ i₂ : Fin m}
    (hcluster : (runDataSplitting ℓ y splitRule solver T).assignment i₁ =
      (runDataSplitting ℓ y splitRule solver T).assignment i₂) (k : Fin K) :
    bdnnLayerOut (runDataSplitting ℓ y splitRule solver T).params (x i₁) k =
      bdnnLayerOut (runDataSplitting ℓ y splitRule solver T).params (x i₂) k :=
  reducedMINLP_same_activation_in_cluster M₁ M_hidden
    (runDataSplitting ℓ y splitRule solver T).feasible hcluster k

/-- The reduced MINLP objective after `T` epochs equals the empirical risk of the returned BDNN. -/
theorem runDataSplitting_objective_eq_empiricalRisk {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    (M₁ : ℝ) (M_hidden : Fin K → ℝ) {x : Fin m → Fin (d 0) → ℝ}
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (y : Fin m → Bool)
    (splitRule : (p : ℕ) → ClusterAssignment m p → Fin p → (Fin m → Bool))
    (solver : ReducedMINLPSolver M₁ M_hidden x) (T : ℕ) :
    let s := runDataSplitting ℓ y splitRule solver T
    reducedMINLPObjective ℓ s.assignment y s.clusterAct = bdnnEmpiricalRisk ℓ x y s.params :=
  reducedMINLP_objective_eq_empiricalRisk M₁ M_hidden ℓ
    (runDataSplitting ℓ y splitRule solver T).feasible

/-- Total number of binary `u`-variables `∑_{k=1}^K p · d_k` in the reduced MINLP with `p`
clusters. -/
def reducedMINLPBinaryVarCount (K p : ℕ) (d : Fin (K + 1) → ℕ) : ℕ :=
  ∑ k : Fin K, p * d k.succ

/-- After `T` epochs of Algorithm 2, the reduced MINLP uses `(T + 1) * ∑ k, d_{k+1}` binary
activation variables, bounded by `K * (T + 1) * D` (`O(K(T + 1))` for maximum layer width
`D`). -/
theorem runDataSplitting_binaryVarCount_le {K m : ℕ} [NeZero K] {d : Fin (K + 1) → ℕ}
    {M₁ : ℝ} {M_hidden : Fin K → ℝ} {x : Fin m → Fin (d 0) → ℝ}
    (ℓ : Bool → (Fin (d (Fin.last K)) → ℝ) → ℝ) (y : Fin m → Bool)
    (splitRule : (p : ℕ) → ClusterAssignment m p → Fin p → (Fin m → Bool))
    (solver : ReducedMINLPSolver M₁ M_hidden x) (T D : ℕ)
    (hD : ∀ k : Fin K, d k.succ ≤ D) :
    reducedMINLPBinaryVarCount K (runDataSplitting ℓ y splitRule solver T).numClusters d ≤
      K * (T + 1) * D := by
  rw [reducedMINLPBinaryVarCount, runDataSplitting_numClusters]
  calc
    ∑ k : Fin K, (T + 1) * d k.succ
      ≤ ∑ _k : Fin K, (T + 1) * D :=
          Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_left (T + 1) (hD k)
    _ = K * ((T + 1) * D) := by simp
    _ = K * (T + 1) * D := by ring

end

end Papers.arxiv_2110_11382

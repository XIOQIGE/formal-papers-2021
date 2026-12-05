module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Quang Dinh, Diep N. Nguyen, Dinh Thai
   Hoang, Pham Tran Vu, Eryk Dutkiewicz, "Enabling Large-Scale Federated Learning over Wireless
   Edge Networks", arXiv:2109.10489 (v1), https://arxiv.org/abs/2109.10489. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Federated Learning System Model and In-Network Aggregation (`arXiv:2109.10489v1`)

Formalizes Sections 2.1, 2.2, and 3.1 of Thinh Quang Dinh, Diep N. Nguyen, Dinh Thai Hoang,
Pham Tran Vu, and Eryk Dutkiewicz, *"Enabling Large-Scale Federated Learning over Wireless Edge
Networks"* (`arXiv:2109.10489v1`):

- **Federated learning objective and FedAvg updates** (Section 2.1, Eqs. (1)--(3)): global empirical
  loss $P(\mathbf{w})$ on `EuclideanSpace ℝ (Fin d)`, local SGD parameter update $\mathbf{w}_k^t$,
  and weighted centralized global model aggregation $\bm{\psi}^{t+1}$.
- **Physical wireless edge FL network and user association** (Section 2.2, Eqs. (4)--(6)):
  `EdgeFLNetwork M` storing model size $D > 0$, cloud downlink capacity $W^d > 0$, edge fronthaul
  capacities $B^{\mathrm{fr}}_m > 0$, and edge backhaul capacities $B^{\mathrm{bk}}_m > 0$;
  downlink broadcast latency $T^{\mathrm{d}} = D / W^d$; binary association matrices
  `IsAssocMatrix A` and user clusters `assocUsers A m`.
- **In-network aggregation (INA) protocol and model conservation** (Section 3.1, Eqs. (7)--(10)):
  user packets $\bm{\phi}_k^t = (n_k, \mathbf{w}_k^t)$, edge aggregated models $\bm{\chi}_m^t$,
  edge messages $\varphi_m^t$, global INA aggregation, and exact algebraic conservation of the
  FedAvg global model (`inaGlobalModel_eq_fedAvgGlobalModel`,
  `inaGlobalModelMatrix_eq_fedAvgGlobalModel`).
- **Cloud traffic and computation reduction** (Section 3.1, Theorem 1): upper bounds by $M \cdot D$
  and $M$ aggregations, and the exact $K / M$ reduction factor when all $M$ edge nodes are active
  (`theorem1_cloudUplinkTraffic_reduction`, `theorem1_cloudCompLoad_reduction`).

## Main declarations

- `Papers.arxiv_2109_10489.globalEmpiricalLoss`, `Papers.arxiv_2109_10489.localSgdUpdate`,
  `Papers.arxiv_2109_10489.fedAvgGlobalModel`: Federated Learning primal risk and FedAvg updates.
- `Papers.arxiv_2109_10489.EdgeFLNetwork`, `Papers.arxiv_2109_10489.broadcastLatency`:
  wireless edge FL network parameters and downlink broadcasting latency.
- `Papers.arxiv_2109_10489.IsAssocMatrix`, `Papers.arxiv_2109_10489.assocUsers`,
  `Papers.arxiv_2109_10489.assignOfAssocMatrix`,
  `Papers.arxiv_2109_10489.assocMatrixOfAssign`: binary user-to-edge association matrices and
  induced assignments.
- `Papers.arxiv_2109_10489.userPacket`, `Papers.arxiv_2109_10489.edgeAggregatedModel`,
  `Papers.arxiv_2109_10489.edgeMessage`, `Papers.arxiv_2109_10489.inaGlobalModel`,
  `Papers.arxiv_2109_10489.inaGlobalModelMatrix`,
  `Papers.arxiv_2109_10489.inaGlobalModel_eq_fedAvgGlobalModel`,
  `Papers.arxiv_2109_10489.inaGlobalModelMatrix_eq_fedAvgGlobalModel`: INA packet hierarchy and
  exact global model conservation theorems.
- `Papers.arxiv_2109_10489.theorem1_cloudUplinkTraffic_reduction`,
  `Papers.arxiv_2109_10489.theorem1_cloudCompLoad_reduction`: Theorem 1 cloud traffic and
  computation reduction.

## Source correspondence

- Section 2.1, Eqs. (1)--(3) (`camera_proof.tex`, lines 315--335): `globalEmpiricalLoss`,
  `localSgdUpdate`, `fedAvgGlobalModel`.
- Section 2.2, Eqs. (4)--(6) (`camera_proof.tex`, lines 346--377): `EdgeFLNetwork`,
  `broadcastLatency`, `IsAssocMatrix`, `assocUsers`.
- Section 3.1, Eqs. (7)--(10) & Theorem 1 (`camera_proof.tex`, lines 379--403): `userPacket`,
  `edgeAggregatedModel`, `edgeMessage`, `inaGlobalModel`, `inaGlobalModel_eq_fedAvgGlobalModel`,
  `theorem1_cloudUplinkTraffic_reduction`, `theorem1_cloudCompLoad_reduction`.

## Formalization Notes

None in the declarations of this module.
-/

public section

namespace Papers.arxiv_2109_10489

open scoped InnerProductSpace

/-! ### Section 2.1: Federated Learning Model and FedAvg Updates -/

section FederatedLearning

/-- Global Federated Learning empirical risk objective `P(w)` on `EuclideanSpace ℝ (Fin d)` with
sample feature vectors `x i`, sample loss functions `loss i`, regularizer `reg`, and regularization
weight `ξ`. -/
noncomputable def globalEmpiricalLoss {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (loss : Fin n → ℝ → ℝ) (reg : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin n, loss i (inner ℝ (x i) w)) / (n : ℝ) + ξ * reg w

/-- Definitional unfolding of `globalEmpiricalLoss`. -/
lemma globalEmpiricalLoss_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (loss : Fin n → ℝ → ℝ) (reg : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    globalEmpiricalLoss x loss reg ξ w =
      (∑ i : Fin n, loss i (inner ℝ (x i) w)) / (n : ℝ) + ξ * reg w := by
  rfl

/-- Evaluation rule for `globalEmpiricalLoss`. -/
@[simp]
lemma globalEmpiricalLoss_apply {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (loss : Fin n → ℝ → ℝ) (reg : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    globalEmpiricalLoss x loss reg ξ w =
      (∑ i : Fin n, loss i (inner ℝ (x i) w)) / (n : ℝ) + ξ * reg w := by
  rfl

/-- Local stochastic gradient descent parameter update from global iterate `ψ` with step size `η`,
sample loss `loss`, and regularizer `reg`. -/
noncomputable def localSgdUpdate {d : ℕ} (loss : EuclideanSpace ℝ (Fin d) → ℝ)
    (reg : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ψ - η • (gradient loss ψ + gradient reg ψ)

/-- Definitional unfolding of `localSgdUpdate`. -/
lemma localSgdUpdate_def {d : ℕ} (loss : EuclideanSpace ℝ (Fin d) → ℝ)
    (reg : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d)) :
    localSgdUpdate loss reg η ψ = ψ - η • (gradient loss ψ + gradient reg ψ) := by
  rfl

/-- Evaluation rule for `localSgdUpdate`. -/
@[simp]
lemma localSgdUpdate_apply {d : ℕ} (loss : EuclideanSpace ℝ (Fin d) → ℝ)
    (reg : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d)) :
    localSgdUpdate loss reg η ψ = ψ - η • (gradient loss ψ + gradient reg ψ) := by
  rfl

/-- Centralized FedAvg global model update `ψ^{t+1} = (1 / n) ∑_{k=1}^K n_k w_k^t` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def fedAvgGlobalModel {K d : ℕ} (nSample : Fin K → ℕ)
    (localModels : Fin K → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((∑ k : Fin K, (nSample k : ℝ))⁻¹) • ∑ k : Fin K, (nSample k : ℝ) • localModels k

/-- Definitional unfolding of `fedAvgGlobalModel`. -/
lemma fedAvgGlobalModel_def {K d : ℕ} (nSample : Fin K → ℕ)
    (localModels : Fin K → EuclideanSpace ℝ (Fin d)) :
    fedAvgGlobalModel nSample localModels =
      ((∑ k : Fin K, (nSample k : ℝ))⁻¹) • ∑ k : Fin K, (nSample k : ℝ) • localModels k := by
  rfl

/-- Evaluation rule for `fedAvgGlobalModel`. -/
@[simp]
lemma fedAvgGlobalModel_apply {K d : ℕ} (nSample : Fin K → ℕ)
    (localModels : Fin K → EuclideanSpace ℝ (Fin d)) :
    fedAvgGlobalModel nSample localModels =
      ((∑ k : Fin K, (nSample k : ℝ))⁻¹) • ∑ k : Fin K, (nSample k : ℝ) • localModels k := by
  rfl

end FederatedLearning

/-! ### Sections 2.2 & 3.1: Wireless Edge Network, INA Protocol, and Theorem 1 -/

section NetworkAndINA

/-- Physical parameters of a wireless edge Federated Learning network with `M` edge nodes
(indexed by `Fin M`, representing `M \ {0} = {1, ..., M}` alongside the macro base station / cloud
server): model data size `D`, cloud downlink capacity `W^d`, edge fronthaul capacities `B^{fr}_m`,
and edge backhaul capacities `B^{bk}_m`. -/
@[ext]
structure EdgeFLNetwork (M : ℕ) where
  /-- Common model parameter size `D > 0`. -/
  modelSize : ℝ
  /-- Cloud downlink broadcast capacity `W^d > 0`. -/
  cloudDownlink : ℝ
  /-- Uplink fronthaul bandwidth capacity `B^{fr}_m > 0` of edge node `m`. -/
  fronthaulCap : Fin M → ℝ
  /-- Uplink backhaul capacity `B^{bk}_m > 0` between edge node `m` and the cloud server. -/
  backhaulCap : Fin M → ℝ
  /-- Positivity of model parameter size `D`. -/
  modelSize_pos : 0 < modelSize
  /-- Positivity of cloud downlink capacity `W^d`. -/
  cloudDownlink_pos : 0 < cloudDownlink
  /-- Positivity of every edge node's fronthaul capacity `B^{fr}_m`. -/
  fronthaulCap_pos : ∀ m, 0 < fronthaulCap m
  /-- Positivity of every edge node's backhaul capacity `B^{bk}_m`. -/
  backhaulCap_pos : ∀ m, 0 < backhaulCap m

/-- Downlink global model broadcasting latency `T^d = D / W^d`. -/
noncomputable def broadcastLatency {M : ℕ} (net : EdgeFLNetwork M) : ℝ :=
  net.modelSize / net.cloudDownlink

/-- Definitional unfolding of `broadcastLatency`. -/
lemma broadcastLatency_def {M : ℕ} (net : EdgeFLNetwork M) :
    broadcastLatency net = net.modelSize / net.cloudDownlink := by
  rfl

/-- Evaluation rule for `broadcastLatency`. -/
@[simp]
lemma broadcastLatency_apply {M : ℕ} (net : EdgeFLNetwork M) :
    broadcastLatency net = net.modelSize / net.cloudDownlink := by
  rfl

/-- Positivity of downlink broadcasting latency `T^d > 0`. -/
lemma broadcastLatency_pos {M : ℕ} (net : EdgeFLNetwork M) : 0 < broadcastLatency net :=
  div_pos net.modelSize_pos net.cloudDownlink_pos

/-- Predicate asserting that `A : Matrix (Fin K) (Fin M) ℝ` is a valid binary uplink association
matrix: every entry `A k m` lies in `{0, 1}` and each user `k` associates with a unique edge node
(`∑ m, A k m = 1`). -/
def IsAssocMatrix {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ) : Prop :=
  (∀ k m, A k m = 0 ∨ A k m = 1) ∧ ∀ k, ∑ m, A k m = 1

/-- Definitional unfolding of `IsAssocMatrix`. -/
lemma isAssocMatrix_def {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ) :
    IsAssocMatrix A = ((∀ k m, A k m = 0 ∨ A k m = 1) ∧ ∀ k, ∑ m, A k m = 1) := by
  rfl

/-- Equivalence characterization of `IsAssocMatrix`. -/
@[simp, grind =]
lemma isAssocMatrix_iff {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ) :
    IsAssocMatrix A ↔ (∀ k m, A k m = 0 ∨ A k m = 1) ∧ ∀ k, ∑ m, A k m = 1 :=
  Iff.rfl

/-- Set of mobile users `K_m = {k | A k m = 1}` associated with edge node `m`. -/
noncomputable def assocUsers {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) :
    Finset (Fin K) :=
  let _ := Classical.decPred fun k : Fin K ↦ A k m = 1
  Finset.univ.filter fun k : Fin K ↦ A k m = 1

/-- Definitional unfolding of `assocUsers`. -/
lemma assocUsers_def {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) :
    assocUsers A m = @Finset.filter (Fin K) (fun k ↦ A k m = 1)
      (Classical.decPred fun k ↦ A k m = 1) Finset.univ := by
  rfl

/-- Membership characterization for `assocUsers`. -/
@[simp]
lemma mem_assocUsers_iff {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ) (m : Fin M) (k : Fin K) :
    k ∈ assocUsers A m ↔ A k m = 1 := by
  classical
  simp [assocUsers_def]

/-- For a valid binary association matrix `A`, each user `k` belongs to `assocUsers A m` for a
unique edge node `m`. -/
lemma existsUnique_mem_assocUsers {K M : ℕ} {A : Matrix (Fin K) (Fin M) ℝ}
    (hA : IsAssocMatrix A) (k : Fin K) :
    ∃! m : Fin M, k ∈ assocUsers A m := by
  classical
  have hex : ∃ m : Fin M, A k m = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ m : Fin M, A k m = 0 := fun m ↦ (hA.1 k m).resolve_right (hnone m)
    have hsum := hA.2 k
    simp [hzero] at hsum
  obtain ⟨m₀, hm₀⟩ := hex
  refine ⟨m₀, (mem_assocUsers_iff A m₀ k).mpr hm₀, fun m hm ↦ ?_⟩
  by_contra hne
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin M)), (0 : ℝ) ≤ A k j := fun j _ ↦ by
    rcases hA.1 k j with h0 | h1 <;> linarith
  have hle : A k m₀ + A k m ≤ ∑ j : Fin M, A k j := by
    change (fun j ↦ A k j) m₀ + (fun j ↦ A k j) m ≤ ∑ j : Fin M, A k j
    rw [← Finset.sum_pair (Ne.symm hne)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun j _ _ ↦ hnonneg j (Finset.mem_univ j)
  rw [hm₀, (mem_assocUsers_iff A m k).mp hm, hA.2 k] at hle
  linarith

/-- Canonical assignment `Fin K → Fin M` induced by a valid binary association matrix `A`. -/
noncomputable def assignOfAssocMatrix {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ)
    (hA : IsAssocMatrix A) (k : Fin K) : Fin M :=
  (existsUnique_mem_assocUsers hA k).choose

/-- Specification of `assignOfAssocMatrix`: `k` lies in `assocUsers A (assignOfAssocMatrix A hA k)`.
-/
lemma mem_assocUsers_assignOfAssocMatrix {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ)
    (hA : IsAssocMatrix A) (k : Fin K) :
    k ∈ assocUsers A (assignOfAssocMatrix A hA k) :=
  (existsUnique_mem_assocUsers hA k).choose_spec.1

/-- Uniqueness characterization of `assignOfAssocMatrix`. -/
@[simp]
lemma assignOfAssocMatrix_eq_iff {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ)
    (hA : IsAssocMatrix A) (k : Fin K) (m : Fin M) :
    assignOfAssocMatrix A hA k = m ↔ k ∈ assocUsers A m := by
  constructor
  · rintro rfl
    exact mem_assocUsers_assignOfAssocMatrix A hA k
  · intro hm
    exact ((existsUnique_mem_assocUsers hA k).choose_spec.2 m hm).symm

/-- Binary association matrix induced by an assignment function `assign : Fin K → Fin M`. -/
def assocMatrixOfAssign {K M : ℕ} (assign : Fin K → Fin M) : Matrix (Fin K) (Fin M) ℝ :=
  Matrix.of fun k m ↦ if assign k = m then 1 else 0

/-- Definitional unfolding of `assocMatrixOfAssign`. -/
lemma assocMatrixOfAssign_def {K M : ℕ} (assign : Fin K → Fin M) :
    assocMatrixOfAssign assign = Matrix.of fun k m ↦ if assign k = m then 1 else 0 := by
  rfl

/-- Evaluation rule for `assocMatrixOfAssign`. -/
@[simp]
lemma assocMatrixOfAssign_apply {K M : ℕ} (assign : Fin K → Fin M) (k : Fin K) (m : Fin M) :
    assocMatrixOfAssign assign k m = if assign k = m then 1 else 0 := by
  rfl

/-- Every `assocMatrixOfAssign assign` is a valid binary association matrix. -/
lemma isAssocMatrix_assocMatrixOfAssign {K M : ℕ} (assign : Fin K → Fin M) :
    IsAssocMatrix (assocMatrixOfAssign assign) := by
  refine ⟨fun k m ↦ ?_, fun k ↦ ?_⟩
  · by_cases h : assign k = m <;> simp [h]
  · simp

/-- Evaluation of `assocUsers` on `assocMatrixOfAssign assign`. -/
@[simp]
lemma assocUsers_assocMatrixOfAssign {K M : ℕ} (assign : Fin K → Fin M) (m : Fin M) :
    assocUsers (assocMatrixOfAssign assign) m =
      Finset.univ.filter fun k : Fin K ↦ assign k = m := by
  ext k
  simp [mem_assocUsers_iff]

/-- Every valid binary association matrix `A` is reconstructed from its induced assignment
`assignOfAssocMatrix A hA`. -/
lemma assocMatrixOfAssign_assignOfAssocMatrix {K M : ℕ} {A : Matrix (Fin K) (Fin M) ℝ}
    (hA : IsAssocMatrix A) :
    assocMatrixOfAssign (assignOfAssocMatrix A hA) = A := by
  ext k m
  rw [assocMatrixOfAssign_apply]
  by_cases hkm : assignOfAssocMatrix A hA k = m
  · simp only [hkm, ↓reduceIte]
    exact ((mem_assocUsers_iff A m k).mp
      ((assignOfAssocMatrix_eq_iff A hA k m).mp hkm)).symm
  · simp only [hkm, ↓reduceIte]
    have hnot1 : A k m ≠ 1 := fun h1 ↦
      hkm ((assignOfAssocMatrix_eq_iff A hA k m).mpr
        ((mem_assocUsers_iff A m k).mpr h1))
    exact (((isAssocMatrix_iff A).mp hA).1 k m).resolve_right hnot1 |>.symm

/-- User sets `assocUsers A m` are pairwise disjoint for a valid binary association matrix `A`. -/
lemma pairwiseDisjoint_assocUsers {K M : ℕ} {A : Matrix (Fin K) (Fin M) ℝ} (hA : IsAssocMatrix A) :
    (Set.univ : Set (Fin M)).PairwiseDisjoint (assocUsers A) := by
  intro m₁ _ m₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  have h1 := (assignOfAssocMatrix_eq_iff A hA k m₁).mpr hk₁
  have h2 := (assignOfAssocMatrix_eq_iff A hA k m₂).mpr hk₂
  exact hne (h1.symm.trans h2)

/-- For a valid binary association matrix `A`, the sets `assocUsers A m` partition `Finset.univ`
and their cardinalities sum to `K`. -/
lemma biUnion_assocUsers_and_sum_card {K M : ℕ} {A : Matrix (Fin K) (Fin M) ℝ}
    (hA : IsAssocMatrix A) :
    (Finset.univ : Finset (Fin M)).biUnion (assocUsers A) = Finset.univ ∧
      ∑ m : Fin M, (assocUsers A m).card = K := by
  have hbi : (Finset.univ : Finset (Fin M)).biUnion (assocUsers A) = Finset.univ := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨assignOfAssocMatrix A hA k, mem_assocUsers_assignOfAssocMatrix A hA k⟩
  refine ⟨hbi, ?_⟩
  rw [← Finset.card_biUnion (fun m₁ _ m₂ _ hne ↦
    pairwiseDisjoint_assocUsers hA (Set.mem_univ m₁) (Set.mem_univ m₂) hne),
    hbi, Finset.card_fin]

/-- User packet `φ_k^t = (n_k, w_k^t)` pairing local dataset size `nSample k` with local model
parameters `localModels k`. -/
def userPacket {K d : ℕ} (nSample : Fin K → ℕ)
    (localModels : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    ℕ × EuclideanSpace ℝ (Fin d) :=
  (nSample k, localModels k)

/-- Definitional unfolding of `userPacket`. -/
lemma userPacket_def {K d : ℕ} (nSample : Fin K → ℕ)
    (localModels : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    userPacket nSample localModels k = (nSample k, localModels k) := by
  rfl

/-- Evaluation rule for `userPacket`. -/
@[simp]
lemma userPacket_apply {K d : ℕ} (nSample : Fin K → ℕ)
    (localModels : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    userPacket nSample localModels k = (nSample k, localModels k) := by
  rfl

/-- Aggregated local model `χ_m^t` computed at edge node `m` over its assigned users
`{k | assign k = m}`. -/
noncomputable def edgeAggregatedModel {K M d : ℕ} (assign : Fin K → Fin M)
    (nSample : Fin K → ℕ) (localModels : Fin K → EuclideanSpace ℝ (Fin d))
    (m : Fin M) : EuclideanSpace ℝ (Fin d) :=
  let Km := Finset.univ.filter fun k : Fin K ↦ assign k = m
  ((∑ k ∈ Km, (nSample k : ℝ))⁻¹) • ∑ k ∈ Km, (nSample k : ℝ) • localModels k

/-- Definitional unfolding of `edgeAggregatedModel`. -/
lemma edgeAggregatedModel_def {K M d : ℕ} (assign : Fin K → Fin M)
    (nSample : Fin K → ℕ) (localModels : Fin K → EuclideanSpace ℝ (Fin d))
    (m : Fin M) :
    edgeAggregatedModel assign nSample localModels m =
      ((∑ k ∈ Finset.univ.filter fun k : Fin K ↦ assign k = m, (nSample k : ℝ))⁻¹) •
        ∑ k ∈ Finset.univ.filter fun k : Fin K ↦ assign k = m,
          (nSample k : ℝ) • localModels k := by
  rfl

/-- Evaluation rule for `edgeAggregatedModel`. -/
@[simp]
lemma edgeAggregatedModel_apply {K M d : ℕ} (assign : Fin K → Fin M)
    (nSample : Fin K → ℕ) (localModels : Fin K → EuclideanSpace ℝ (Fin d))
    (m : Fin M) :
    edgeAggregatedModel assign nSample localModels m =
      ((∑ k ∈ Finset.univ.filter fun k : Fin K ↦ assign k = m, (nSample k : ℝ))⁻¹) •
        ∑ k ∈ Finset.univ.filter fun k : Fin K ↦ assign k = m,
          (nSample k : ℝ) • localModels k := by
  rfl

/-- Message `φ_m^t` transmitted from edge node `m` to the cloud server, carrying total edge sample
weight `∑_{k ∈ K_m} n_k` and aggregated model `χ_m^t`. -/
noncomputable def edgeMessage {K M d : ℕ} (assign : Fin K → Fin M)
    (nSample : Fin K → ℕ) (localModels : Fin K → EuclideanSpace ℝ (Fin d))
    (m : Fin M) : ℕ × EuclideanSpace ℝ (Fin d) :=
  let Km := Finset.univ.filter fun k : Fin K ↦ assign k = m
  (∑ k ∈ Km, nSample k, edgeAggregatedModel assign nSample localModels m)

/-- Definitional unfolding of `edgeMessage`. -/
lemma edgeMessage_def {K M d : ℕ} (assign : Fin K → Fin M)
    (nSample : Fin K → ℕ) (localModels : Fin K → EuclideanSpace ℝ (Fin d))
    (m : Fin M) :
    edgeMessage assign nSample localModels m =
      (∑ k ∈ Finset.univ.filter fun k : Fin K ↦ assign k = m, nSample k,
        edgeAggregatedModel assign nSample localModels m) := by
  rfl

/-- Evaluation rule for `edgeMessage`. -/
@[simp]
lemma edgeMessage_apply {K M d : ℕ} (assign : Fin K → Fin M)
    (nSample : Fin K → ℕ) (localModels : Fin K → EuclideanSpace ℝ (Fin d))
    (m : Fin M) :
    edgeMessage assign nSample localModels m =
      (∑ k ∈ Finset.univ.filter fun k : Fin K ↦ assign k = m, nSample k,
        edgeAggregatedModel assign nSample localModels m) := by
  rfl

/-- Global model computed at the cloud server from the edge node messages `φ_m^t`. -/
noncomputable def inaGlobalModel {K M d : ℕ} (assign : Fin K → Fin M)
    (nSample : Fin K → ℕ) (localModels : Fin K → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let msgs := edgeMessage assign nSample localModels
  ((∑ m : Fin M, ((msgs m).1 : ℝ))⁻¹) • ∑ m : Fin M, ((msgs m).1 : ℝ) • (msgs m).2

/-- Definitional unfolding of `inaGlobalModel`. -/
lemma inaGlobalModel_def {K M d : ℕ} (assign : Fin K → Fin M)
    (nSample : Fin K → ℕ) (localModels : Fin K → EuclideanSpace ℝ (Fin d)) :
    inaGlobalModel assign nSample localModels =
      ((∑ m : Fin M, ((edgeMessage assign nSample localModels m).1 : ℝ))⁻¹) •
        ∑ m : Fin M,
          ((edgeMessage assign nSample localModels m).1 : ℝ) •
            (edgeMessage assign nSample localModels m).2 := by
  rfl

/-- Evaluation rule for `inaGlobalModel`. -/
@[simp]
lemma inaGlobalModel_apply {K M d : ℕ} (assign : Fin K → Fin M)
    (nSample : Fin K → ℕ) (localModels : Fin K → EuclideanSpace ℝ (Fin d)) :
    inaGlobalModel assign nSample localModels =
      ((∑ m : Fin M, ((edgeMessage assign nSample localModels m).1 : ℝ))⁻¹) •
        ∑ m : Fin M,
          ((edgeMessage assign nSample localModels m).1 : ℝ) •
            (edgeMessage assign nSample localModels m).2 := by
  rfl

/-- **Exact Global Model Conservation Theorem**: For any assignment `assign : Fin K → Fin M`,
in-network aggregation (`inaGlobalModel`) produces the exact same global model as centralized
FedAvg (`fedAvgGlobalModel`). -/
theorem inaGlobalModel_eq_fedAvgGlobalModel {K M d : ℕ} (assign : Fin K → Fin M)
    (nSample : Fin K → ℕ) (localModels : Fin K → EuclideanSpace ℝ (Fin d)) :
    inaGlobalModel assign nSample localModels = fedAvgGlobalModel nSample localModels := by
  rw [inaGlobalModel_def, fedAvgGlobalModel_def]
  have hden : (∑ m : Fin M, ((edgeMessage assign nSample localModels m).1 : ℝ)) =
      ∑ k : Fin K, (nSample k : ℝ) := by
    simp only [edgeMessage_apply, Nat.cast_sum]
    exact Finset.sum_fiberwise_of_maps_to (fun k _ ↦ Finset.mem_univ (assign k))
      (fun k ↦ (nSample k : ℝ))
  have hnum : (∑ m : Fin M, ((edgeMessage assign nSample localModels m).1 : ℝ) •
        (edgeMessage assign nSample localModels m).2) =
      ∑ k : Fin K, (nSample k : ℝ) • localModels k := by
    have hterm : ∀ m : Fin M,
        ((edgeMessage assign nSample localModels m).1 : ℝ) •
          (edgeMessage assign nSample localModels m).2 =
        ∑ k ∈ Finset.univ.filter fun k : Fin K ↦ assign k = m,
          (nSample k : ℝ) • localModels k := by
      intro m
      set Km := Finset.univ.filter fun k : Fin K ↦ assign k = m
      set S : ℝ := ∑ k ∈ Km, (nSample k : ℝ)
      have hcast : ((∑ k ∈ Km, nSample k : ℕ) : ℝ) = S := by simp [S]
      rw [edgeMessage_apply, edgeAggregatedModel_apply, hcast]
      change S • (S⁻¹ • ∑ k ∈ Km, (nSample k : ℝ) • localModels k) =
        ∑ k ∈ Km, (nSample k : ℝ) • localModels k
      by_cases hS : S = 0
      · rw [hS, zero_smul]
        symm
        apply Finset.sum_eq_zero
        intro k hk
        have hnonneg : ∀ j ∈ Km, (0 : ℝ) ≤ (nSample j : ℝ) := fun j _ ↦ Nat.cast_nonneg _
        have hk0 : (nSample k : ℝ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hS k hk
        rw [hk0, zero_smul]
      · exact smul_inv_smul₀ hS _
    simp_rw [hterm]
    exact Finset.sum_fiberwise_of_maps_to (fun k _ ↦ Finset.mem_univ (assign k))
      (fun k ↦ (nSample k : ℝ) • localModels k)
  rw [hden, hnum]

/-- Matrix-indexed INA global model aggregation over a binary association matrix `A`. -/
noncomputable def inaGlobalModelMatrix {K M d : ℕ} (A : Matrix (Fin K) (Fin M) ℝ)
    (nSample : Fin K → ℕ) (localModels : Fin K → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let edgeWeight (m : Fin M) : ℝ := ∑ k ∈ assocUsers A m, (nSample k : ℝ)
  let edgeAvg (m : Fin M) : EuclideanSpace ℝ (Fin d) :=
    (edgeWeight m)⁻¹ • ∑ k ∈ assocUsers A m, (nSample k : ℝ) • localModels k
  ((∑ m : Fin M, edgeWeight m)⁻¹) • ∑ m : Fin M, edgeWeight m • edgeAvg m

/-- Definitional unfolding of `inaGlobalModelMatrix`. -/
lemma inaGlobalModelMatrix_def {K M d : ℕ} (A : Matrix (Fin K) (Fin M) ℝ)
    (nSample : Fin K → ℕ) (localModels : Fin K → EuclideanSpace ℝ (Fin d)) :
    inaGlobalModelMatrix A nSample localModels =
      ((∑ m : Fin M, ∑ k ∈ assocUsers A m, (nSample k : ℝ))⁻¹) •
        ∑ m : Fin M, (∑ k ∈ assocUsers A m, (nSample k : ℝ)) •
          ((∑ k ∈ assocUsers A m, (nSample k : ℝ))⁻¹ •
            ∑ k ∈ assocUsers A m, (nSample k : ℝ) • localModels k) := by
  rfl

/-- Matrix-form **Global Model Conservation Theorem**: for any valid binary association matrix `A`,
`inaGlobalModelMatrix A nSample localModels = fedAvgGlobalModel nSample localModels`. -/
theorem inaGlobalModelMatrix_eq_fedAvgGlobalModel {K M d : ℕ} {A : Matrix (Fin K) (Fin M) ℝ}
    (hA : IsAssocMatrix A) (nSample : Fin K → ℕ)
    (localModels : Fin K → EuclideanSpace ℝ (Fin d)) :
    inaGlobalModelMatrix A nSample localModels = fedAvgGlobalModel nSample localModels := by
  have hfilter : ∀ m : Fin M,
      assocUsers A m = Finset.univ.filter fun k : Fin K ↦ assignOfAssocMatrix A hA k = m := by
    intro m
    ext k
    simp [assignOfAssocMatrix_eq_iff]
  have heq : inaGlobalModelMatrix A nSample localModels =
      inaGlobalModel (assignOfAssocMatrix A hA) nSample localModels := by
    rw [inaGlobalModelMatrix_def, inaGlobalModel_def]
    simp only [edgeMessage_apply, edgeAggregatedModel_apply, Nat.cast_sum, hfilter]
  rw [heq, inaGlobalModel_eq_fedAvgGlobalModel]

/-- Number of active edge nodes (edge nodes with at least one associated user) under `A`. -/
noncomputable def activeEdgeCount {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ) : ℕ :=
  (Finset.univ.filter fun m : Fin M ↦ (assocUsers A m).Nonempty).card

/-- Definitional unfolding of `activeEdgeCount`. -/
lemma activeEdgeCount_def {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ) :
    activeEdgeCount A =
      (Finset.univ.filter fun m : Fin M ↦ (assocUsers A m).Nonempty).card := by
  rfl

/-- The number of active edge nodes is at most `M`. -/
lemma activeEdgeCount_le {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ) :
    activeEdgeCount A ≤ M := by
  rw [activeEdgeCount_def]
  exact (Finset.card_filter_le (Finset.univ : Finset (Fin M)) _).trans (by simp)

/-- When every edge node has at least one associated user, `activeEdgeCount A = M`. -/
lemma activeEdgeCount_eq_of_forall_nonempty {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ)
    (hne : ∀ m : Fin M, (assocUsers A m).Nonempty) :
    activeEdgeCount A = M := by
  rw [activeEdgeCount_def, Finset.filter_true_of_mem (fun m _ ↦ hne m), Finset.card_fin]

/-- Cloud uplink traffic `K * D` under a conventional star topology (or Non-INC forwarding). -/
def starCloudUplinkTraffic (K : ℕ) {M : ℕ} (net : EdgeFLNetwork M) : ℝ :=
  (K : ℝ) * net.modelSize

/-- Definitional unfolding of `starCloudUplinkTraffic`. -/
lemma starCloudUplinkTraffic_def (K : ℕ) {M : ℕ} (net : EdgeFLNetwork M) :
    starCloudUplinkTraffic K net = (K : ℝ) * net.modelSize := by
  rfl

/-- Evaluation rule for `starCloudUplinkTraffic`. -/
@[simp]
lemma starCloudUplinkTraffic_apply (K : ℕ) {M : ℕ} (net : EdgeFLNetwork M) :
    starCloudUplinkTraffic K net = (K : ℝ) * net.modelSize := by
  rfl

/-- Cloud uplink traffic under the INA protocol, where each active edge node sends a single
aggregated model of size `D` to the cloud server. -/
noncomputable def inaCloudUplinkTraffic {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) : ℝ :=
  (activeEdgeCount A : ℝ) * net.modelSize

/-- Definitional unfolding of `inaCloudUplinkTraffic`. -/
lemma inaCloudUplinkTraffic_def {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) :
    inaCloudUplinkTraffic net A = (activeEdgeCount A : ℝ) * net.modelSize := by
  rfl

/-- Evaluation rule for `inaCloudUplinkTraffic`. -/
@[simp]
lemma inaCloudUplinkTraffic_apply {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) :
    inaCloudUplinkTraffic net A = (activeEdgeCount A : ℝ) * net.modelSize := by
  rfl

/-- Number of model aggregations performed at the cloud node under a star topology (`K`). -/
def starCloudCompLoad (K : ℕ) : ℕ := K

/-- Definitional unfolding of `starCloudCompLoad`. -/
lemma starCloudCompLoad_def (K : ℕ) : starCloudCompLoad K = K := by rfl

/-- Evaluation rule for `starCloudCompLoad`. -/
@[simp]
lemma starCloudCompLoad_apply (K : ℕ) : starCloudCompLoad K = K := by rfl

/-- Number of model aggregations performed at the cloud node under INA (`activeEdgeCount A ≤ M`). -/
noncomputable def inaCloudCompLoad {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ) : ℕ :=
  activeEdgeCount A

/-- Definitional unfolding of `inaCloudCompLoad`. -/
lemma inaCloudCompLoad_def {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ) :
    inaCloudCompLoad A = activeEdgeCount A := by rfl

/-- Evaluation rule for `inaCloudCompLoad`. -/
@[simp]
lemma inaCloudCompLoad_apply {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ) :
    inaCloudCompLoad A = activeEdgeCount A := by rfl

/-- **Theorem 1 (Cloud Uplink Traffic Reduction)**: Under INA, cloud uplink traffic is at most
`M * D` (so `(K : ℝ) * inaCloudUplinkTraffic net A ≤ (M : ℝ) * starCloudUplinkTraffic K net`),
and when every edge node has at least one associated user (`0 < M`), the reduction ratio
`starCloudUplinkTraffic K net / inaCloudUplinkTraffic net A` equals `K / M`. -/
theorem theorem1_cloudUplinkTraffic_reduction {K M : ℕ} (net : EdgeFLNetwork M)
    (A : Matrix (Fin K) (Fin M) ℝ) :
    inaCloudUplinkTraffic net A ≤ (M : ℝ) * net.modelSize ∧
      (K : ℝ) * inaCloudUplinkTraffic net A ≤ (M : ℝ) * starCloudUplinkTraffic K net ∧
      (0 < M → (∀ m : Fin M, (assocUsers A m).Nonempty) →
        starCloudUplinkTraffic K net / inaCloudUplinkTraffic net A = (K : ℝ) / (M : ℝ)) := by
  have hleM : (activeEdgeCount A : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (activeEdgeCount_le A)
  have hD : 0 < net.modelSize := net.modelSize_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [inaCloudUplinkTraffic_apply]
    exact mul_le_mul_of_nonneg_right hleM hD.le
  · rw [inaCloudUplinkTraffic_apply, starCloudUplinkTraffic_apply]
    calc
      (K : ℝ) * ((activeEdgeCount A : ℝ) * net.modelSize)
        = ((activeEdgeCount A : ℝ) * net.modelSize) * (K : ℝ) := by ring
      _ ≤ ((M : ℝ) * net.modelSize) * (K : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hleM hD.le) (Nat.cast_nonneg K)
      _ = (M : ℝ) * ((K : ℝ) * net.modelSize) := by ring
  · intro hM hne
    rw [starCloudUplinkTraffic_apply, inaCloudUplinkTraffic_apply,
      activeEdgeCount_eq_of_forall_nonempty A hne]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    have hD0 : net.modelSize ≠ 0 := ne_of_gt hD
    field_simp

/-- **Theorem 1 (Cloud Computation Load Reduction)**: Under INA, the number of models aggregated at
the cloud server is at most `M` (so `K * inaCloudCompLoad A ≤ M * starCloudCompLoad K`), and when
every edge node has at least one associated user (`0 < M`), the computation reduction ratio
`(starCloudCompLoad K : ℝ) / (inaCloudCompLoad A : ℝ)` equals `K / M`. -/
theorem theorem1_cloudCompLoad_reduction {K M : ℕ} (A : Matrix (Fin K) (Fin M) ℝ) :
    inaCloudCompLoad A ≤ M ∧
      K * inaCloudCompLoad A ≤ M * starCloudCompLoad K ∧
      (0 < M → (∀ m : Fin M, (assocUsers A m).Nonempty) →
        (starCloudCompLoad K : ℝ) / (inaCloudCompLoad A : ℝ) = (K : ℝ) / (M : ℝ)) := by
  have hle : activeEdgeCount A ≤ M := activeEdgeCount_le A
  refine ⟨hle, ?_, ?_⟩
  · rw [inaCloudCompLoad_apply, starCloudCompLoad_apply, mul_comm K]
    exact Nat.mul_le_mul_right K hle
  · intro _ hne
    rw [starCloudCompLoad_apply, inaCloudCompLoad_apply,
      activeEdgeCount_eq_of_forall_nonempty A hne]

end NetworkAndINA

end Papers.arxiv_2109_10489

module

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Formation Geometry, Cooperative Localization Graphs, and Safety Specifications

Formalization of Section 2 (`Problem Statement`) of Hamid Emadi, Harshvardhan Uppaluru,
Hashem Ashrafiuon, and Hossein Rastgoftar, *Collision-Free Continuum Deformation Coordination of
a Multi-Quadcopter System Using Cooperative Localization* (`arXiv:2111.05821`, 2021-11-10):

1. **Agents & cooperative localization digraphs**: index partition `AgentIdx m := Fin 3 ⊕ Fin m`,
   `agentIdxEquiv`, `IsCooperativeLocalizationGraph` (leader self-loops, loopless followers with
   in-degree `3`), and injective 3-neighbor maps `IsFollowerInNeighborMap`.
2. **Planar reference & barycentric coordinates**: `embedXY`, `barycentricRefMatrix`,
   `det_barycentricRefMatrix_ne_zero_iff_affineIndependent`, `barycentricWeights`, and
   identification with `AffineBasis.coord` (`barycentricWeights_eq_affineBasis_coord`).
3. **Homogeneous deformation & containment**: `homogeneousDeform`, `followerDesiredPos`,
   `followerDesiredPos_eq_homogeneousDeform`, and `followerDesiredPos_mem_convexHull`.
4. **Safety specifications & collision avoidance**: `SatisfiesRotorSpeedSafety`,
   `SatisfiesTrackingSafety`, `collisionFree_of_satisfiesTrackingSafety`, and
   `desiredDist_ge_of_homogeneousDeform_lowerBound`.
5. **Non-vacuity witnesses**: explicit right-triangle 3-leader / 2-follower configuration,
   cooperative localization digraph on `Fin 3 ⊕ Fin 2`, and collision-free trajectory witness.

## Main declarations

- `Papers.arxiv_2111_05821.AgentIdx`, `Papers.arxiv_2111_05821.leaderIdx`,
  `Papers.arxiv_2111_05821.followerIdx`,
  `Papers.arxiv_2111_05821.agentIdxEquiv`,
  `Papers.arxiv_2111_05821.IsCooperativeLocalizationGraph`,
  `Papers.arxiv_2111_05821.IsFollowerInNeighborMap`,
  `Papers.arxiv_2111_05821.exists_isFollowerInNeighborMap`,
  `Papers.arxiv_2111_05821.followerInNeighbors`
- `Papers.arxiv_2111_05821.embedXY`, `Papers.arxiv_2111_05821.embedXYLinearIsometry`,
  `Papers.arxiv_2111_05821.barycentricRefMatrix`,
  `Papers.arxiv_2111_05821.det_barycentricRefMatrix_ne_zero_iff_affineIndependent`,
  `Papers.arxiv_2111_05821.barycentricWeights`, `Papers.arxiv_2111_05821.leaderAffineBasis`,
  `Papers.arxiv_2111_05821.barycentricWeights_eq_affineBasis_coord`,
  `Papers.arxiv_2111_05821.sum_barycentricWeights_eq_one`,
  `Papers.arxiv_2111_05821.barycentricWeights_reconstruct`,
  `Papers.arxiv_2111_05821.barycentricWeights_embedXY_reconstruct`,
  `Papers.arxiv_2111_05821.mem_convexHull_iff_nonneg_barycentricWeights`
- `Papers.arxiv_2111_05821.homogeneousDeform`, `Papers.arxiv_2111_05821.followerDesiredPos`,
  `Papers.arxiv_2111_05821.followerDesiredPos_eq_homogeneousDeform`,
  `Papers.arxiv_2111_05821.followerDesiredPos_mem_convexHull`
- `Papers.arxiv_2111_05821.SatisfiesRotorSpeedSafety`,
  `Papers.arxiv_2111_05821.SatisfiesTrackingSafety`,
  `Papers.arxiv_2111_05821.dist_pos_of_satisfiesTrackingSafety`,
  `Papers.arxiv_2111_05821.collisionFree_of_satisfiesTrackingSafety`,
  `Papers.arxiv_2111_05821.desiredDist_ge_of_homogeneousDeform_lowerBound`,
  `Papers.arxiv_2111_05821.collisionFree_of_homogeneousDeform`
- `Papers.arxiv_2111_05821.witnessLeaders`, `Papers.arxiv_2111_05821.witnessFollowers`,
  `Papers.arxiv_2111_05821.witnessDigraph`, `Papers.arxiv_2111_05821.witnessNbr`,
  `Papers.arxiv_2111_05821.isCooperativeLocalizationGraph_witnessDigraph`,
  `Papers.arxiv_2111_05821.witness_safety_and_collisionFree`,
  `Papers.arxiv_2111_05821.witness_negative_benchmarks`

## Source correspondence

- `mainECC.tex`, Section 2 (Problem Statement,
  lines 119–209): `AgentIdx`, `IsCooperativeLocalizationGraph`, `IsFollowerInNeighborMap`,
  `embedXY`, `barycentricRefMatrix`, `barycentricWeights`,
  `homogeneousDeform`, `followerDesiredPos`,
  `SatisfiesRotorSpeedSafety`, and `SatisfiesTrackingSafety`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2111_05821

section AgentsAndDigraph

/-- Index type for `3` leaders (`Sum.inl`) and `m` followers (`Sum.inr`). -/
abbrev AgentIdx (m : ℕ) : Type := Fin 3 ⊕ Fin m
/-- Index embedding of the `3` leader quadcopters into `AgentIdx m`. -/
def leaderIdx {m : ℕ} (j : Fin 3) : AgentIdx m := Sum.inl j
lemma leaderIdx_def {m : ℕ} : (leaderIdx (m := m) : Fin 3 → AgentIdx m) = Sum.inl := by rfl
@[simp, grind =] theorem leaderIdx_apply {m : ℕ} (j : Fin 3) :
    leaderIdx (m := m) j = Sum.inl j := by rfl
/-- `leaderIdx` is injective. -/
theorem leaderIdx_injective {m : ℕ} : Function.Injective (leaderIdx (m := m)) := Sum.inl_injective
/-- Index embedding of the `m` follower quadcopters into `AgentIdx m`. -/
def followerIdx {m : ℕ} (i : Fin m) : AgentIdx m := Sum.inr i
lemma followerIdx_def {m : ℕ} : (followerIdx (m := m) : Fin m → AgentIdx m) = Sum.inr := by rfl
@[simp, grind =] theorem followerIdx_apply {m : ℕ} (i : Fin m) :
    followerIdx (m := m) i = Sum.inr i := by rfl
/-- `followerIdx` is injective. -/
theorem followerIdx_injective {m : ℕ} : Function.Injective (followerIdx (m := m)) :=
  Sum.inr_injective
/-- Leader and follower indices are always distinct. -/
theorem leaderIdx_ne_followerIdx {m : ℕ} (j : Fin 3) (i : Fin m) :
    leaderIdx (m := m) j ≠ followerIdx (m := m) i := Sum.inl_ne_inr

/-- Canonical bijection between `AgentIdx m` and `Fin (3 + m)`, ordering leaders before
followers. -/
def agentIdxEquiv (m : ℕ) : AgentIdx m ≃ Fin (3 + m) := finSumFinEquiv
lemma agentIdxEquiv_def (m : ℕ) : agentIdxEquiv m = finSumFinEquiv := by rfl
@[simp, grind =] theorem agentIdxEquiv_apply (m : ℕ) (x : AgentIdx m) :
    agentIdxEquiv m x = finSumFinEquiv x := by rfl
@[simp, grind =] theorem agentIdxEquiv_symm_apply (m : ℕ) (k : Fin (3 + m)) :
    (agentIdxEquiv m).symm k = finSumFinEquiv.symm k := by rfl
/-- `agentIdxEquiv m` maps leader `j` to `Fin.castAdd m j`. -/
theorem agentIdxEquiv_leaderIdx (m : ℕ) (j : Fin 3) :
    agentIdxEquiv m (leaderIdx j) = Fin.castAdd m j := by rfl
/-- `agentIdxEquiv m` maps follower `i` to `Fin.natAdd 3 i`. -/
theorem agentIdxEquiv_followerIdx (m : ℕ) (i : Fin m) :
    agentIdxEquiv m (followerIdx i) = Fin.natAdd 3 i := by rfl

/-- A directed graph `G` on `AgentIdx m` is a cooperative localization digraph if every leader has
a self-loop (GPS measurement) and every follower has no self-loop and exact in-degree `3`. -/
def IsCooperativeLocalizationGraph {m : ℕ} (G : Digraph (AgentIdx m)) : Prop :=
  (∀ j : Fin 3, G.Adj (Sum.inl j) (Sum.inl j)) ∧
    (∀ i : Fin m, ¬ G.Adj (Sum.inr i) (Sum.inr i)) ∧
    (∀ i : Fin m, (G.inNeighborSet (Sum.inr i)).ncard = 3)
lemma isCooperativeLocalizationGraph_def {m : ℕ} (G : Digraph (AgentIdx m)) :
    IsCooperativeLocalizationGraph G =
      ((∀ j : Fin 3, G.Adj (Sum.inl j) (Sum.inl j)) ∧
        (∀ i : Fin m, ¬ G.Adj (Sum.inr i) (Sum.inr i)) ∧
        (∀ i : Fin m, (G.inNeighborSet (Sum.inr i)).ncard = 3)) := by rfl
@[simp, grind =] theorem isCooperativeLocalizationGraph_iff {m : ℕ} (G : Digraph (AgentIdx m)) :
    IsCooperativeLocalizationGraph G ↔
      (∀ j : Fin 3, G.Adj (Sum.inl j) (Sum.inl j)) ∧
        (∀ i : Fin m, ¬ G.Adj (Sum.inr i) (Sum.inr i)) ∧
        (∀ i : Fin m, (G.inNeighborSet (Sum.inr i)).ncard = 3) := .rfl

/-- Every leader in a cooperative localization digraph has a self-loop. -/
theorem IsCooperativeLocalizationGraph.leader_adj_self {m : ℕ} {G : Digraph (AgentIdx m)}
    (hG : IsCooperativeLocalizationGraph G) (j : Fin 3) : G.Adj (Sum.inl j) (Sum.inl j) := hG.1 j
/-- No follower in a cooperative localization digraph has a self-loop. -/
theorem IsCooperativeLocalizationGraph.not_follower_adj_self {m : ℕ} {G : Digraph (AgentIdx m)}
    (hG : IsCooperativeLocalizationGraph G) (i : Fin m) : ¬ G.Adj (Sum.inr i) (Sum.inr i) :=
  hG.2.1 i
/-- Every follower in a cooperative localization digraph has `inNeighborSet` cardinality `3`. -/
theorem IsCooperativeLocalizationGraph.ncard_inNeighborSet_eq_three {m : ℕ}
    {G : Digraph (AgentIdx m)} (hG : IsCooperativeLocalizationGraph G) (i : Fin m) :
    (G.inNeighborSet (Sum.inr i)).ncard = 3 := hG.2.2 i
/-- Every follower in a cooperative localization digraph has `Digraph.inDegree` equal to `3`. -/
theorem IsCooperativeLocalizationGraph.inDegree_follower_eq_three {m : ℕ}
    {G : Digraph (AgentIdx m)} (hG : IsCooperativeLocalizationGraph G) (i : Fin m) :
    G.inDegree (Sum.inr i) = 3 := by
  rw [Digraph.inDegree_eq_ncard, hG.ncard_inNeighborSet_eq_three i]
/-- Any in-neighbor of a follower in a cooperative localization digraph differs from it. -/
theorem IsCooperativeLocalizationGraph.ne_follower_of_adj {m : ℕ} {G : Digraph (AgentIdx m)}
    (hG : IsCooperativeLocalizationGraph G) {u : AgentIdx m} {i : Fin m}
    (hadj : G.Adj u (Sum.inr i)) : u ≠ Sum.inr i :=
  fun heq ↦ hG.not_follower_adj_self i (heq ▸ hadj)

/-- Predicate stating that `nbr i : Fin 3 → AgentIdx m` enumerates three distinct in-neighbors of
follower `i` in `G`. -/
def IsFollowerInNeighborMap {m : ℕ} (G : Digraph (AgentIdx m))
    (nbr : Fin m → Fin 3 → AgentIdx m) : Prop :=
  ∀ i : Fin m, Function.Injective (nbr i) ∧ ∀ k : Fin 3, G.Adj (nbr i k) (Sum.inr i)
lemma isFollowerInNeighborMap_def {m : ℕ} (G : Digraph (AgentIdx m))
    (nbr : Fin m → Fin 3 → AgentIdx m) :
    IsFollowerInNeighborMap G nbr =
      (∀ i : Fin m, Function.Injective (nbr i) ∧ ∀ k : Fin 3, G.Adj (nbr i k) (Sum.inr i)) := by rfl
@[simp, grind =] theorem isFollowerInNeighborMap_iff {m : ℕ} (G : Digraph (AgentIdx m))
    (nbr : Fin m → Fin 3 → AgentIdx m) :
    IsFollowerInNeighborMap G nbr ↔
      ∀ i : Fin m, Function.Injective (nbr i) ∧ ∀ k : Fin 3, G.Adj (nbr i k) (Sum.inr i) := .rfl

/-- For each follower `i`, `nbr i` is injective whenever `IsFollowerInNeighborMap G nbr` holds. -/
theorem IsFollowerInNeighborMap.injective {m : ℕ} {G : Digraph (AgentIdx m)}
    {nbr : Fin m → Fin 3 → AgentIdx m} (hnbr : IsFollowerInNeighborMap G nbr) (i : Fin m) :
    Function.Injective (nbr i) := (hnbr i).1
/-- Each enumerated neighbor `nbr i k` has a directed arc to `Sum.inr i`. -/
theorem IsFollowerInNeighborMap.adj {m : ℕ} {G : Digraph (AgentIdx m)}
    {nbr : Fin m → Fin 3 → AgentIdx m} (hnbr : IsFollowerInNeighborMap G nbr) (i : Fin m)
    (k : Fin 3) : G.Adj (nbr i k) (Sum.inr i) := (hnbr i).2 k

/-- When follower `i` has exact in-degree `3`, the range of `nbr i` equals `G.inNeighborSet
(Sum.inr i)`. -/
theorem IsFollowerInNeighborMap.range_eq_inNeighborSet {m : ℕ} {G : Digraph (AgentIdx m)}
    {nbr : Fin m → Fin 3 → AgentIdx m} (hnbr : IsFollowerInNeighborMap G nbr)
    (hcard : ∀ i : Fin m, (G.inNeighborSet (Sum.inr i)).ncard = 3) (i : Fin m) :
    Set.range (nbr i) = G.inNeighborSet (Sum.inr i) := by
  have hsub : Set.range (nbr i) ⊆ G.inNeighborSet (Sum.inr i) := by
    rintro u ⟨k, rfl⟩; exact Digraph.mem_inNeighborSet_iff.mpr (hnbr.adj i k)
  have hcardRange : (Set.range (nbr i)).ncard = 3 := by
    rw [Set.ncard_range_of_injective (hnbr.injective i), Nat.card_fin]
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [hcard i, hcardRange]) (Set.toFinite _)

/-- If every follower `i` has exact `inNeighborSet` cardinality `3`, there exists an injective
3-tuple enumeration `nbr` of its in-neighbors. -/
theorem exists_isFollowerInNeighborMap_of_ncard {m : ℕ} {G : Digraph (AgentIdx m)}
    (hcard : ∀ i : Fin m, (G.inNeighborSet (Sum.inr i)).ncard = 3) :
    ∃ nbr : Fin m → Fin 3 → AgentIdx m, IsFollowerInNeighborMap G nbr := by
  classical
  have hex : ∀ i : Fin m,
      ∃ f : Fin 3 → AgentIdx m, Function.Injective f ∧ ∀ k : Fin 3, G.Adj (f k) (Sum.inr i) := by
    intro i
    obtain ⟨x, y, z, hxy, hxz, hyz, hset⟩ := Set.ncard_eq_three.mp (hcard i)
    refine ⟨![x, y, z], fun a b hab ↦ ?_, fun k ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all
    · have hk : ![x, y, z] k ∈ G.inNeighborSet (Sum.inr i) := by rw [hset]; fin_cases k <;> simp
      exact Digraph.mem_inNeighborSet_iff.mp hk
  exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec⟩

/-- Every cooperative localization digraph admits an injective 3-neighbor map for all followers. -/
theorem exists_isFollowerInNeighborMap {m : ℕ} {G : Digraph (AgentIdx m)}
    (hG : IsCooperativeLocalizationGraph G) :
    ∃ nbr : Fin m → Fin 3 → AgentIdx m, IsFollowerInNeighborMap G nbr :=
  exists_isFollowerInNeighborMap_of_ncard hG.ncard_inNeighborSet_eq_three

/-- Canonical noncomputable choice of an injective 3-neighbor enumeration for followers in a
cooperative localization digraph. -/
noncomputable def followerInNeighbors {m : ℕ} {G : Digraph (AgentIdx m)}
    (hG : IsCooperativeLocalizationGraph G) : Fin m → Fin 3 → AgentIdx m :=
  (exists_isFollowerInNeighborMap hG).choose
/-- `followerInNeighbors hG` satisfies `IsFollowerInNeighborMap G`. -/
theorem followerInNeighbors_isFollowerInNeighborMap {m : ℕ} {G : Digraph (AgentIdx m)}
    (hG : IsCooperativeLocalizationGraph G) :
    IsFollowerInNeighborMap G (followerInNeighbors hG) :=
  (exists_isFollowerInNeighborMap hG).choose_spec

end AgentsAndDigraph

section PlanarBarycentric

/-- Canonical embedding of the planar `x-y` position `(x, y)` into 3D space as `(x, y, 0)`. -/
def embedXY (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p 0, p 1, 0]
lemma embedXY_def (p : EuclideanSpace ℝ (Fin 2)) :
    embedXY p = WithLp.toLp 2 ![p 0, p 1, 0] := by rfl
@[simp, grind =] theorem embedXY_apply (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    embedXY p i = ![p 0, p 1, 0] i := by rfl
/-- `embedXY` preserves `0`. -/
theorem embedXY_zero : embedXY 0 = 0 := by ext i; fin_cases i <;> simp
/-- `embedXY` preserves vector addition. -/
theorem embedXY_add (p q : EuclideanSpace ℝ (Fin 2)) : embedXY (p + q) = embedXY p + embedXY q := by
  ext i; fin_cases i <;> simp
/-- `embedXY` preserves scalar multiplication. -/
theorem embedXY_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : embedXY (c • p) = c • embedXY p := by
  ext i; fin_cases i <;> simp
/-- `embedXY` preserves vector subtraction. -/
theorem embedXY_sub (p q : EuclideanSpace ℝ (Fin 2)) : embedXY (p - q) = embedXY p - embedXY q := by
  ext i; fin_cases i <;> simp
/-- `embedXY` preserves finite sums. -/
theorem embedXY_sum {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 2)) :
    embedXY (∑ j ∈ s, f j) = ∑ j ∈ s, embedXY (f j) := by
  induction s using Finset.cons_induction with
  | empty => simp [embedXY_zero]
  | cons a s ha ih => simp [Finset.sum_cons, embedXY_add, ih]
/-- `embedXY` preserves the Euclidean norm. -/
theorem norm_embedXY (p : EuclideanSpace ℝ (Fin 2)) : ‖embedXY p‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp
/-- `embedXY` preserves Euclidean distance. -/
theorem dist_embedXY (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (embedXY p) (embedXY q) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm, ← embedXY_sub, norm_embedXY]
/-- `embedXY` is injective. -/
theorem embedXY_injective : Function.Injective embedXY := by
  intro p q hpq; ext i; fin_cases i
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hpq
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hpq

/-- `embedXY` packaged as an `ℝ`-linear isometry `EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ]
EuclideanSpace ℝ (Fin 3)`. -/
def embedXYLinearIsometry : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := embedXY; map_add' := embedXY_add; map_smul' := embedXY_smul; norm_map' := norm_embedXY
@[simp] theorem embedXYLinearIsometry_apply (p : EuclideanSpace ℝ (Fin 2)) :
    embedXYLinearIsometry p = embedXY p := by rfl

/-- The `3 × 3` homogeneous planar reference matrix whose `j`-th column is `(rL₀ j 0, rL₀ j 1, 1)`
(Equation `eq: alpha`). -/
def barycentricRefMatrix (rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ![rL₀ j 0, rL₀ j 1, 1] i
lemma barycentricRefMatrix_def (rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    barycentricRefMatrix rL₀ = Matrix.of fun i j ↦ ![rL₀ j 0, rL₀ j 1, 1] i := by rfl
@[simp, grind =] theorem barycentricRefMatrix_apply
    (rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i j : Fin 3) :
    barycentricRefMatrix rL₀ i j = ![rL₀ j 0, rL₀ j 1, 1] i := by rfl

private lemma barycentricRefMatrix_mulVec_eq_vec_iff (rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (c : ℝ) (w : Fin 3 → ℝ) :
    barycentricRefMatrix rL₀ *ᵥ w = ![p 0, p 1, c] ↔
      (∑ j : Fin 3, w j • rL₀ j = p ∧ ∑ j : Fin 3, w j = c) := by
  have hc : ((barycentricRefMatrix rL₀ *ᵥ w) 0 = (∑ j : Fin 3, w j • rL₀ j) 0) ∧
      ((barycentricRefMatrix rL₀ *ᵥ w) 1 = (∑ j : Fin 3, w j • rL₀ j) 1) ∧
      ((barycentricRefMatrix rL₀ *ᵥ w) 2 = ∑ j : Fin 3, w j) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨fun h ↦ ⟨?_, by simpa [hc.2.2] using congrFun h 2⟩, fun ⟨hvec, hsum⟩ ↦ ?_⟩
  · ext i; fin_cases i
    · simpa [hc.1] using congrFun h 0
    · simpa [hc.2.1] using congrFun h 1
  · ext i; fin_cases i
    · simpa [hc.1] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hvec
    · simpa [hc.2.1] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hvec
    · simpa [hc.2.2] using hsum

/-- Kernel characterization of `barycentricRefMatrix`: `A *ᵥ w = 0` holds iff `w` sums to `0` and
`∑ j, w j • rL₀ j = 0`. -/
theorem barycentricRefMatrix_mulVec_eq_zero_iff (rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (w : Fin 3 → ℝ) :
    barycentricRefMatrix rL₀ *ᵥ w = 0 ↔ (∑ j : Fin 3, w j • rL₀ j = 0 ∧ ∑ j : Fin 3, w j = 0) := by
  have hz : ![((0 : EuclideanSpace ℝ (Fin 2)) 0), ((0 : EuclideanSpace ℝ (Fin 2)) 1), (0 : ℝ)] =
      (0 : Fin 3 → ℝ) := by ext i; fin_cases i <;> simp
  rw [← hz]
  exact barycentricRefMatrix_mulVec_eq_vec_iff rL₀ 0 0 w

/-- Linear-system characterization of `barycentricRefMatrix`: `A *ᵥ w = ![p 0, p 1, 1]` holds iff
`∑ j, w j • rL₀ j = p` and `∑ j, w j = 1`. -/
theorem barycentricRefMatrix_mulVec_eq_iff (rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) (w : Fin 3 → ℝ) :
    barycentricRefMatrix rL₀ *ᵥ w = ![p 0, p 1, 1] ↔
      (∑ j : Fin 3, w j • rL₀ j = p ∧ ∑ j : Fin 3, w j = 1) :=
  barycentricRefMatrix_mulVec_eq_vec_iff rL₀ p 1 w

/-- The homogeneous planar reference matrix `barycentricRefMatrix rL₀` has nonzero determinant if
and only if the three leader reference positions `rL₀` are affinely independent in `ℝ²`. -/
theorem det_barycentricRefMatrix_ne_zero_iff_affineIndependent
    (rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    (barycentricRefMatrix rL₀).det ≠ 0 ↔ AffineIndependent ℝ rL₀ := by
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_col_iff,
    Fintype.linearIndependent_iff, affineIndependent_iff_of_fintype]
  have hcol : ∀ w : Fin 3 → ℝ,
      (∑ j : Fin 3, w j • (barycentricRefMatrix rL₀).col j) = barycentricRefMatrix rL₀ *ᵥ w := by
    intro w; ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
  constructor
  · intro h w hsum hwsub
    apply h w
    rw [hcol, barycentricRefMatrix_mulVec_eq_zero_iff]
    rw [Finset.univ.weightedVSub_eq_linear_combination hsum] at hwsub
    exact ⟨hwsub, hsum⟩
  · intro h w hsum
    rw [hcol, barycentricRefMatrix_mulVec_eq_zero_iff] at hsum
    refine h w hsum.2 ?_
    rw [Finset.univ.weightedVSub_eq_linear_combination hsum.2]
    exact hsum.1

/-- Barycentric weights `α = A⁻¹ *ᵥ ![p 0, p 1, 1]` of a planar point `p` relative to three
leader reference positions `rL₀` (Equation `eq: alpha`). -/
noncomputable def barycentricWeights (rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  (barycentricRefMatrix rL₀)⁻¹ *ᵥ ![p 0, p 1, 1]
lemma barycentricWeights_def (rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    barycentricWeights rL₀ p = (barycentricRefMatrix rL₀)⁻¹ *ᵥ ![p 0, p 1, 1] := by rfl
/-- Solving the matrix equation in `barycentricWeights` when `rL₀` is affinely independent. -/
theorem barycentricRefMatrix_mulVec_barycentricWeights {rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ rL₀) (p : EuclideanSpace ℝ (Fin 2)) :
    barycentricRefMatrix rL₀ *ᵥ barycentricWeights rL₀ p = ![p 0, p 1, 1] := by
  have hdet : IsUnit (barycentricRefMatrix rL₀).det :=
    Ne.isUnit (det_barycentricRefMatrix_ne_zero_iff_affineIndependent rL₀ |>.mpr h)
  rw [barycentricWeights_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]
/-- When `rL₀` is affinely independent, the barycentric weights of `p` sum to `1`. -/
theorem sum_barycentricWeights_eq_one {rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ rL₀) (p : EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin 3, barycentricWeights rL₀ p j = 1 :=
  ((barycentricRefMatrix_mulVec_eq_iff rL₀ p _).mp
    (barycentricRefMatrix_mulVec_barycentricWeights h p)).2
/-- When `rL₀` is affinely independent, `barycentricWeights rL₀ p` reconstructs `p`. -/
theorem barycentricWeights_reconstruct {rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ rL₀) (p : EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin 3, barycentricWeights rL₀ p j • rL₀ j = p :=
  ((barycentricRefMatrix_mulVec_eq_iff rL₀ p _).mp
    (barycentricRefMatrix_mulVec_barycentricWeights h p)).1
/-- When `rL₀` is affinely independent, `barycentricWeights rL₀ p` reconstructs `embedXY p`. -/
theorem barycentricWeights_embedXY_reconstruct {rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ rL₀) (p : EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin 3, barycentricWeights rL₀ p j • embedXY (rL₀ j) = embedXY p := by
  calc
    ∑ j : Fin 3, barycentricWeights rL₀ p j • embedXY (rL₀ j)
        = ∑ j : Fin 3, embedXY (barycentricWeights rL₀ p j • rL₀ j) :=
          Finset.sum_congr rfl fun j _ ↦ (embedXY_smul _ _).symm
    _ = embedXY (∑ j : Fin 3, barycentricWeights rL₀ p j • rL₀ j) := (embedXY_sum _ _).symm
    _ = embedXY p := by rw [barycentricWeights_reconstruct h p]

/-- Canonical `AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2))` formed by three affinely
independent leader reference positions `rL₀`. -/
noncomputable def leaderAffineBasis (rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ rL₀) : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨rL₀, h, (h.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)⟩
lemma leaderAffineBasis_def (rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ rL₀) :
    leaderAffineBasis rL₀ h =
      ⟨rL₀, h, (h.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)⟩ := by rfl
@[simp, grind =] theorem coe_leaderAffineBasis (rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ rL₀) : ⇑(leaderAffineBasis rL₀ h) = rL₀ := by rfl
/-- The matrix-defined `barycentricWeights rL₀ p j` coincide with `(leaderAffineBasis rL₀ h).coord
j p`. -/
theorem barycentricWeights_eq_affineBasis_coord {rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ rL₀) (p : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) :
    barycentricWeights rL₀ p j = (leaderAffineBasis rL₀ h).coord j p := by
  have hsum := sum_barycentricWeights_eq_one h p
  have hp : Finset.univ.affineCombination ℝ (leaderAffineBasis rL₀ h)
      (barycentricWeights rL₀ p) = p := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hsum, coe_leaderAffineBasis]
    exact barycentricWeights_reconstruct h p
  conv_rhs => rw [← hp]
  exact ((leaderAffineBasis rL₀ h).coord_apply_combination_of_mem (Finset.mem_univ j) hsum).symm
/-- At leader `k`, `barycentricWeights rL₀ (rL₀ k)` reduces to the Kronecker delta. -/
theorem barycentricWeights_leader {rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ rL₀) (k j : Fin 3) :
    barycentricWeights rL₀ (rL₀ k) j = if j = k then 1 else 0 := by
  classical
  rw [barycentricWeights_eq_affineBasis_coord h]
  change (leaderAffineBasis rL₀ h).coord j (leaderAffineBasis rL₀ h k) = _
  exact (leaderAffineBasis rL₀ h).coord_apply j k
/-- A planar point `p` lies in `convexHull ℝ (Set.range rL₀)` iff all three barycentric weights
are nonnegative. -/
theorem mem_convexHull_iff_nonneg_barycentricWeights {rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ rL₀) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ convexHull ℝ (Set.range rL₀) ↔ ∀ j : Fin 3, 0 ≤ barycentricWeights rL₀ p j := by
  constructor
  · intro hp j
    rw [convexHull_range_eq_exists_affineCombination] at hp
    rcases hp with ⟨s, w, hw0, hw1, rfl⟩
    rw [barycentricWeights_eq_affineBasis_coord h]
    change 0 ≤ (leaderAffineBasis rL₀ h).coord j (s.affineCombination ℝ (leaderAffineBasis rL₀ h) w)
    by_cases hj : j ∈ s
    · rw [(leaderAffineBasis rL₀ h).coord_apply_combination_of_mem hj hw1]; exact hw0 j hj
    · rw [(leaderAffineBasis rL₀ h).coord_apply_combination_of_notMem hj hw1]
  · intro hnonneg
    have hsum := sum_barycentricWeights_eq_one h p
    have hp : Finset.univ.affineCombination ℝ rL₀ (barycentricWeights rL₀ p) = p := by
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hsum]
      exact barycentricWeights_reconstruct h p
    rw [← hp]
    exact affineCombination_mem_convexHull (fun j _ ↦ hnonneg j) hsum

end PlanarBarycentric

section HomogeneousDeformation

/-- Homogeneous continuum deformation map `r₀ ↦ Q(t, t₀) (r₀ - d(t₀)) + d(t)` in `ℝ³`
(Equation `equ: desired trajectory`). -/
def homogeneousDeform (Q : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (d : ℝ → EuclideanSpace ℝ (Fin 3)) (t₀ t : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Q t t₀ *ᵥ (r₀ - d t₀).ofLp) + d t
lemma homogeneousDeform_def (Q : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (d : ℝ → EuclideanSpace ℝ (Fin 3)) (t₀ t : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    homogeneousDeform Q d t₀ t r₀ = WithLp.toLp 2 (Q t t₀ *ᵥ (r₀ - d t₀).ofLp) + d t := by rfl

/-- When `Q t₀ t₀ = 1`, `homogeneousDeform` acts as the identity at initial time `t₀`. -/
theorem homogeneousDeform_self_of_eq_one {Q : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (d : ℝ → EuclideanSpace ℝ (Fin 3)) {t₀ : ℝ} (hQ : Q t₀ t₀ = 1)
    (r₀ : EuclideanSpace ℝ (Fin 3)) :
    homogeneousDeform Q d t₀ t₀ r₀ = r₀ := by
  rw [homogeneousDeform_def, hQ, Matrix.one_mulVec]; ext i; simp

/-- `homogeneousDeform` commutes with affine combinations of arbitrary weights summing to `1`. -/
theorem homogeneousDeform_affineCombination {ι : Type*} (s : Finset ι)
    (Q : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (d : ℝ → EuclideanSpace ℝ (Fin 3)) (t₀ t : ℝ)
    {w : ι → ℝ} (hw : ∑ j ∈ s, w j = 1) (r : ι → EuclideanSpace ℝ (Fin 3)) :
    ∑ j ∈ s, w j • homogeneousDeform Q d t₀ t (r j) =
      homogeneousDeform Q d t₀ t (∑ j ∈ s, w j • r j) := by
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  simp only [homogeneousDeform_def, WithLp.equiv_apply, WithLp.ofLp_add, WithLp.ofLp_sum,
    WithLp.ofLp_smul, WithLp.ofLp_sub]
  simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul, ← Matrix.mulVec_smul,
    smul_sub]
  rw [← Matrix.mulVec_sum, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]

/-- Desired position of follower `i` at time `t`, given by the barycentric weighted sum of
leaders' desired positions `∑ j, α i j • rLd j t`. -/
def followerDesiredPos {m : ℕ} (α : Fin m → Fin 3 → ℝ)
    (rLd : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin m) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  ∑ j : Fin 3, α i j • rLd j t
lemma followerDesiredPos_def {m : ℕ} (α : Fin m → Fin 3 → ℝ)
    (rLd : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin m) (t : ℝ) :
    followerDesiredPos α rLd i t = ∑ j : Fin 3, α i j • rLd j t := by rfl

/-- When the leaders follow `homogeneousDeform` from planar reference positions `rL₀` and `α i`
equals `barycentricWeights rL₀ (rF₀ i)`, follower `i`'s desired trajectory agrees with
`homogeneousDeform` applied directly to `embedXY (rF₀ i)`. -/
theorem followerDesiredPos_eq_homogeneousDeform {m : ℕ}
    {α : Fin m → Fin 3 → ℝ} {rLd : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3)}
    {Q : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ} {d : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t₀ t : ℝ} {rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    {rF₀ : Fin m → EuclideanSpace ℝ (Fin 2)} {i : Fin m}
    (hLd : ∀ j : Fin 3, rLd j t = homogeneousDeform Q d t₀ t (embedXY (rL₀ j)))
    (hInd : AffineIndependent ℝ rL₀) (hα : α i = barycentricWeights rL₀ (rF₀ i)) :
    followerDesiredPos α rLd i t = homogeneousDeform Q d t₀ t (embedXY (rF₀ i)) := by
  rw [followerDesiredPos_def, hα]
  calc
    ∑ j : Fin 3, barycentricWeights rL₀ (rF₀ i) j • rLd j t
        = ∑ j : Fin 3, barycentricWeights rL₀ (rF₀ i) j •
            homogeneousDeform Q d t₀ t (embedXY (rL₀ j)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hLd j]
    _ = homogeneousDeform Q d t₀ t
          (∑ j : Fin 3, barycentricWeights rL₀ (rF₀ i) j • embedXY (rL₀ j)) :=
        homogeneousDeform_affineCombination Finset.univ Q d t₀ t
          (sum_barycentricWeights_eq_one hInd (rF₀ i)) (fun j ↦ embedXY (rL₀ j))
    _ = homogeneousDeform Q d t₀ t (embedXY (rF₀ i)) := by
        rw [barycentricWeights_embedXY_reconstruct hInd (rF₀ i)]

/-- Whenever follower `i`'s weights `α i` are nonnegative and sum to `1`, `followerDesiredPos` lies
in the convex hull of the leaders' desired positions at time `t`. -/
theorem followerDesiredPos_mem_convexHull {m : ℕ} {α : Fin m → Fin 3 → ℝ}
    {rLd : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin m} {t : ℝ}
    (hnonneg : ∀ j : Fin 3, 0 ≤ α i j) (hsum : ∑ j : Fin 3, α i j = 1) :
    followerDesiredPos α rLd i t ∈ convexHull ℝ (Set.range fun j : Fin 3 ↦ rLd j t) := by
  have hcomb : followerDesiredPos α rLd i t =
      Finset.univ.affineCombination ℝ (fun j : Fin 3 ↦ rLd j t) (α i) := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hsum, followerDesiredPos_def]
  rw [hcomb]
  exact affineCombination_mem_convexHull (fun j _ ↦ hnonneg j) hsum

/-- If `rF₀ i` lies in the planar convex hull of affinely independent leaders `rL₀`, then with
weights `α i = barycentricWeights rL₀ (rF₀ i)`, `followerDesiredPos α rLd i t` lies in the convex
hull of the leaders' desired positions `rLd · t` for every `t`. -/
theorem followerDesiredPos_mem_convexHull_of_mem_convexHull {m : ℕ}
    {α : Fin m → Fin 3 → ℝ} {rLd : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)} {rF₀ : Fin m → EuclideanSpace ℝ (Fin 2)} {i : Fin m}
    (t : ℝ) (hInd : AffineIndependent ℝ rL₀) (hα : α i = barycentricWeights rL₀ (rF₀ i))
    (hmem : rF₀ i ∈ convexHull ℝ (Set.range rL₀)) :
    followerDesiredPos α rLd i t ∈ convexHull ℝ (Set.range fun j : Fin 3 ↦ rLd j t) := by
  rw [followerDesiredPos_def, hα]
  change followerDesiredPos (fun _ ↦ barycentricWeights rL₀ (rF₀ i)) rLd i t ∈ _
  exact followerDesiredPos_mem_convexHull
    ((mem_convexHull_iff_nonneg_barycentricWeights hInd (rF₀ i)).mp hmem)
    (sum_barycentricWeights_eq_one hInd (rF₀ i))

end HomogeneousDeformation

section SafetySpecifications

/-- Rotor-speed safety condition (Equation `safety omega`): every agent `i` and rotor `j : Fin 4`
satisfies `0 < ω i j t ≤ ωMax` for all `t ≥ t₀`. -/
def SatisfiesRotorSpeedSafety {m : ℕ} (ω : AgentIdx m → Fin 4 → ℝ → ℝ) (ωMax : ℝ) (t₀ : ℝ) :
    Prop :=
  ∀ i : AgentIdx m, ∀ j : Fin 4, ∀ t ≥ t₀, 0 < ω i j t ∧ ω i j t ≤ ωMax
lemma satisfiesRotorSpeedSafety_def {m : ℕ} (ω : AgentIdx m → Fin 4 → ℝ → ℝ) (ωMax : ℝ)
    (t₀ : ℝ) :
    SatisfiesRotorSpeedSafety ω ωMax t₀ =
      ∀ i : AgentIdx m, ∀ j : Fin 4, ∀ t ≥ t₀, 0 < ω i j t ∧ ω i j t ≤ ωMax := by rfl
@[simp, grind =] theorem satisfiesRotorSpeedSafety_iff {m : ℕ}
    (ω : AgentIdx m → Fin 4 → ℝ → ℝ) (ωMax : ℝ) (t₀ : ℝ) :
    SatisfiesRotorSpeedSafety ω ωMax t₀ ↔
      ∀ i : AgentIdx m, ∀ j : Fin 4, ∀ t ≥ t₀, 0 < ω i j t ∧ ω i j t ≤ ωMax := .rfl
/-- Rotor-speed safety implies `0 < ωMax`. -/
theorem SatisfiesRotorSpeedSafety.pos_max {m : ℕ} {ω : AgentIdx m → Fin 4 → ℝ → ℝ}
    {ωMax t₀ : ℝ} (h : SatisfiesRotorSpeedSafety ω ωMax t₀) : 0 < ωMax :=
  lt_of_lt_of_le (h (Sum.inl 0) 0 t₀ le_rfl).1 (h (Sum.inl 0) 0 t₀ le_rfl).2

/-- Tracking-error safety condition (Equation `safety r`): every agent `i` satisfies
`‖r i t - r_d i t‖ < δ` for all `t ≥ t₀`. -/
def SatisfiesTrackingSafety {m : ℕ} (r r_d : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3))
    (δ t₀ : ℝ) : Prop :=
  ∀ i : AgentIdx m, ∀ t ≥ t₀, ‖r i t - r_d i t‖ < δ
lemma satisfiesTrackingSafety_def {m : ℕ} (r r_d : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3))
    (δ t₀ : ℝ) :
    SatisfiesTrackingSafety r r_d δ t₀ = ∀ i : AgentIdx m, ∀ t ≥ t₀, ‖r i t - r_d i t‖ < δ := by rfl
@[simp, grind =] theorem satisfiesTrackingSafety_iff {m : ℕ}
    (r r_d : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3)) (δ t₀ : ℝ) :
    SatisfiesTrackingSafety r r_d δ t₀ ↔ ∀ i : AgentIdx m, ∀ t ≥ t₀, ‖r i t - r_d i t‖ < δ := .rfl
/-- Tracking-error safety implies `0 < δ`. -/
theorem SatisfiesTrackingSafety.pos_delta {m : ℕ}
    {r r_d : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3)} {δ t₀ : ℝ}
    (h : SatisfiesTrackingSafety r r_d δ t₀) : 0 < δ :=
  lt_of_le_of_lt (norm_nonneg _) (h (Sum.inl 0) t₀ le_rfl)

/-- Tracking safety `< δ` and desired separation `≥ 2 * δ` imply positive pairwise distances. -/
theorem dist_pos_of_satisfiesTrackingSafety {m : ℕ}
    {r r_d : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3)} {δ t₀ : ℝ}
    (hTrack : SatisfiesTrackingSafety r r_d δ t₀)
    (hSep : ∀ t ≥ t₀, ∀ i k : AgentIdx m, i ≠ k → 2 * δ ≤ dist (r_d i t) (r_d k t)) :
    ∀ t ≥ t₀, ∀ i k : AgentIdx m, i ≠ k → 0 < dist (r i t) (r k t) := by
  intro t ht i k hik
  have htri := dist_triangle4 (r_d i t) (r i t) (r k t) (r_d k t)
  have hi : dist (r_d i t) (r i t) < δ := by simpa [dist_comm, dist_eq_norm] using hTrack i t ht
  have hk : dist (r k t) (r_d k t) < δ := by simpa [dist_eq_norm] using hTrack k t ht
  linarith [hSep t ht i k hik]
/-- Tracking safety `< δ` and desired separation `≥ 2 * δ` prevent collisions for all `t ≥ t₀`. -/
theorem collisionFree_of_satisfiesTrackingSafety {m : ℕ}
    {r r_d : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3)} {δ t₀ : ℝ}
    (hTrack : SatisfiesTrackingSafety r r_d δ t₀)
    (hSep : ∀ t ≥ t₀, ∀ i k : AgentIdx m, i ≠ k → 2 * δ ≤ dist (r_d i t) (r_d k t)) :
    ∀ t ≥ t₀, ∀ i k : AgentIdx m, i ≠ k → r i t ≠ r k t := fun t ht i k hik ↦
  dist_pos.mp (dist_pos_of_satisfiesTrackingSafety hTrack hSep t ht i k hik)

/-- Exact Euclidean distance between two points transformed by `homogeneousDeform`. -/
theorem dist_homogeneousDeform_eq (Q : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (d : ℝ → EuclideanSpace ℝ (Fin 3)) (t₀ t : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    dist (homogeneousDeform Q d t₀ t x) (homogeneousDeform Q d t₀ t y) =
      ‖WithLp.toLp 2 (Q t t₀ *ᵥ (x - y).ofLp)‖ := by
  rw [dist_eq_norm, homogeneousDeform_def, homogeneousDeform_def, add_sub_add_right_eq_sub]
  congr 1; ext j; simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
/-- Lower bound on desired separation under `homogeneousDeform` from a coercivity bound on `Q`. -/
theorem desiredDist_ge_of_homogeneousDeform_lowerBound {m : ℕ}
    {Q : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ} {d : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t₀ t c δ : ℝ} {r₀ : AgentIdx m → EuclideanSpace ℝ (Fin 3)} {i k : AgentIdx m}
    (ht : t₀ ≤ t)
    (hQ : ∀ s ≥ t₀, ∀ v : Fin 3 → ℝ, c * ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 (Q s t₀ *ᵥ v)‖)
    (hδ : 2 * δ ≤ c * dist (r₀ i) (r₀ k)) :
    2 * δ ≤ dist (homogeneousDeform Q d t₀ t (r₀ i)) (homogeneousDeform Q d t₀ t (r₀ k)) := by
  rw [dist_homogeneousDeform_eq]
  have hv := hQ t ht (r₀ i - r₀ k).ofLp
  have hnorm : ‖WithLp.toLp 2 (r₀ i - r₀ k).ofLp‖ = dist (r₀ i) (r₀ k) := (dist_eq_norm _ _).symm
  rw [hnorm] at hv; exact hδ.trans hv
/-- End-to-end collision avoidance combining reference separation `d₀`, coercivity `c`, and `δ`. -/
theorem collisionFree_of_homogeneousDeform {m : ℕ}
    {r r_d : AgentIdx m → ℝ → EuclideanSpace ℝ (Fin 3)}
    {Q : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ} {d : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t₀ c d₀ δ : ℝ} {r₀ : AgentIdx m → EuclideanSpace ℝ (Fin 3)}
    (hrd : ∀ i t, r_d i t = homogeneousDeform Q d t₀ t (r₀ i)) (hc : 0 ≤ c)
    (hQ : ∀ t ≥ t₀, ∀ v : Fin 3 → ℝ, c * ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 (Q t t₀ *ᵥ v)‖)
    (hd₀ : ∀ i k : AgentIdx m, i ≠ k → d₀ ≤ dist (r₀ i) (r₀ k)) (hδ : 2 * δ ≤ c * d₀)
    (hTrack : SatisfiesTrackingSafety r r_d δ t₀) :
    ∀ t ≥ t₀, ∀ i k : AgentIdx m, i ≠ k → r i t ≠ r k t := by
  refine collisionFree_of_satisfiesTrackingSafety hTrack fun t ht i k hik ↦ ?_
  rw [hrd i t, hrd k t]
  exact desiredDist_ge_of_homogeneousDeform_lowerBound ht hQ
    (hδ.trans (mul_le_mul_of_nonneg_left (hd₀ i k hik) hc))

end SafetySpecifications

section Witnesses

/-- Concrete right-triangle reference configuration of `3` leaders in `ℝ²`. -/
def witnessLeaders : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![6, 0]
  | 2 => WithLp.toLp 2 ![0, 6]
/-- Concrete interior reference configuration of `2` followers in `ℝ²`: `(2, 2)` and `(1, 2)`. -/
def witnessFollowers : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![2, 2]
  | 1 => WithLp.toLp 2 ![1, 2]
/-- Combined reference configuration of all `5` agents in `ℝ²`. -/
def witnessRefPlanar : AgentIdx 2 → EuclideanSpace ℝ (Fin 2) :=
  Sum.elim witnessLeaders witnessFollowers
/-- Explicit determinant `36` of `barycentricRefMatrix witnessLeaders`. -/
theorem det_barycentricRefMatrix_witnessLeaders :
    (barycentricRefMatrix witnessLeaders).det = 36 := by
  rw [Matrix.det_fin_three]; norm_num [witnessLeaders]
/-- The three witness leaders are affinely independent in `ℝ²`. -/
theorem affineIndependent_witnessLeaders : AffineIndependent ℝ witnessLeaders :=
  (det_barycentricRefMatrix_ne_zero_iff_affineIndependent witnessLeaders).mp
    (by rw [det_barycentricRefMatrix_witnessLeaders]; norm_num)

private theorem barycentricWeights_witness_eq {p : EuclideanSpace ℝ (Fin 2)} {w : Fin 3 → ℝ}
    (hw : barycentricRefMatrix witnessLeaders *ᵥ w = ![p 0, p 1, 1]) :
    barycentricWeights witnessLeaders p = w := by
  have hdet : IsUnit (barycentricRefMatrix witnessLeaders).det :=
    det_barycentricRefMatrix_witnessLeaders ▸ (by norm_num)
  rw [barycentricWeights_def, ← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- Explicit barycentric weights `(1 / 3, 1 / 3, 1 / 3)` for follower `0` at `(2, 2)`. -/
theorem barycentricWeights_witnessFollowers_zero :
    barycentricWeights witnessLeaders (witnessFollowers 0) = ![1 / 3, 1 / 3, 1 / 3] := by
  refine barycentricWeights_witness_eq ?_
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, witnessLeaders, witnessFollowers] <;>
    norm_num
/-- Explicit barycentric weights `(1 / 2, 1 / 6, 1 / 3)` for follower `1` at `(1, 2)`. -/
theorem barycentricWeights_witnessFollowers_one :
    barycentricWeights witnessLeaders (witnessFollowers 1) = ![1 / 2, 1 / 6, 1 / 3] := by
  refine barycentricWeights_witness_eq ?_
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, witnessLeaders, witnessFollowers] <;>
    norm_num
/-- Both witness followers have strictly positive barycentric weights wrt `witnessLeaders`. -/
theorem barycentricWeights_witnessFollowers_pos (i : Fin 2) (j : Fin 3) :
    0 < barycentricWeights witnessLeaders (witnessFollowers i) j := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [barycentricWeights_witnessFollowers_zero]; fin_cases j <;> norm_num
  · rw [barycentricWeights_witnessFollowers_one]; fin_cases j <;> norm_num

/-- Concrete cooperative localization digraph on `AgentIdx 2 = Fin 3 ⊕ Fin 2`. -/
def witnessDigraph : Digraph (AgentIdx 2) where
  Adj u v := match v with
    | Sum.inl j => u = Sum.inl j
    | Sum.inr 0 => u = Sum.inl 0 ∨ u = Sum.inl 1 ∨ u = Sum.inl 2
    | Sum.inr 1 => u = Sum.inl 0 ∨ u = Sum.inl 2 ∨ u = Sum.inr 0
/-- Explicit 3-neighbor enumeration for `witnessDigraph`. -/
def witnessNbr : Fin 2 → Fin 3 → AgentIdx 2
  | 0 => ![Sum.inl 0, Sum.inl 1, Sum.inl 2]
  | 1 => ![Sum.inl 0, Sum.inl 2, Sum.inr 0]
theorem witnessNbr_zero : witnessNbr 0 = ![Sum.inl 0, Sum.inl 1, Sum.inl 2] := by rfl
theorem witnessNbr_one : witnessNbr 1 = ![Sum.inl 0, Sum.inl 2, Sum.inr 0] := by rfl

/-- `witnessDigraph` is a cooperative localization digraph. -/
theorem isCooperativeLocalizationGraph_witnessDigraph :
    IsCooperativeLocalizationGraph witnessDigraph := by
  refine ⟨fun _ ↦ rfl, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> simp [witnessDigraph]
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have hset : witnessDigraph.inNeighborSet (Sum.inr 0) =
          {Sum.inl 0, Sum.inl 1, Sum.inl 2} := by
        ext u; simp [Digraph.mem_inNeighborSet_iff, witnessDigraph]
      rw [hset]; exact Set.ncard_eq_three.mpr ⟨Sum.inl 0, Sum.inl 1, Sum.inl 2, by decide,
        by decide, by decide, rfl⟩
    · have hset : witnessDigraph.inNeighborSet (Sum.inr 1) =
          {Sum.inl 0, Sum.inl 2, Sum.inr 0} := by
        ext u; simp [Digraph.mem_inNeighborSet_iff, witnessDigraph]
      rw [hset]; exact Set.ncard_eq_three.mpr ⟨Sum.inl 0, Sum.inl 2, Sum.inr 0, by decide,
        by decide, by decide, rfl⟩

/-- `witnessNbr` is a valid injective 3-neighbor map for `witnessDigraph`. -/
theorem isFollowerInNeighborMap_witnessNbr : IsFollowerInNeighborMap witnessDigraph witnessNbr := by
  intro i; fin_cases i <;> refine ⟨fun a b hab ↦ ?_, fun k ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> simp_all [witnessNbr]
  · fin_cases k <;> simp [witnessNbr, witnessDigraph]
  · fin_cases a <;> fin_cases b <;> simp_all [witnessNbr]
  · fin_cases k <;> simp [witnessNbr, witnessDigraph]

private lemma witnessRefPlanar_dist_ge_one {i k : AgentIdx 2} (hik : i ≠ k) :
    1 ≤ dist (embedXY (witnessRefPlanar i)) (embedXY (witnessRefPlanar k)) := by
  rw [dist_embedXY, ← Real.sqrt_one, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_sqrt ?_
  rcases i with i | i <;> rcases k with k | k <;> fin_cases i <;> fin_cases k <;> dsimp at hik <;>
    first | exact absurd rfl hik |
      norm_num [witnessRefPlanar, witnessLeaders, witnessFollowers, Real.dist_eq]

/-- Complete non-vacuity witness instantiating cooperative localization, positive barycentric
weights, leader homogeneous deformation, follower desired trajectory equality and convex-hull
containment, rotor-speed safety, tracking-error safety, and pairwise collision avoidance. -/
theorem witness_safety_and_collisionFree :
    ∃ (G : Digraph (AgentIdx 2)) (nbr : Fin 2 → Fin 3 → AgentIdx 2)
      (Q : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (d : ℝ → EuclideanSpace ℝ (Fin 3))
      (r r_d : AgentIdx 2 → ℝ → EuclideanSpace ℝ (Fin 3))
      (ω : AgentIdx 2 → Fin 4 → ℝ → ℝ) (ωMax δ t₀ : ℝ),
      IsCooperativeLocalizationGraph G ∧
        IsFollowerInNeighborMap G nbr ∧
        AffineIndependent ℝ witnessLeaders ∧
        (∀ i : Fin 2, ∀ j : Fin 3, 0 < barycentricWeights witnessLeaders (witnessFollowers i) j) ∧
        (∀ j : Fin 3, ∀ t : ℝ,
          r_d (Sum.inl j) t = homogeneousDeform Q d t₀ t (embedXY (witnessLeaders j))) ∧
        (∀ i : Fin 2, ∀ t : ℝ,
          followerDesiredPos (fun a ↦ barycentricWeights witnessLeaders (witnessFollowers a))
            (fun j s ↦ r_d (Sum.inl j) s) i t = r_d (Sum.inr i) t) ∧
        (∀ i : Fin 2, ∀ t : ℝ,
          r_d (Sum.inr i) t ∈ convexHull ℝ (Set.range fun j : Fin 3 ↦ r_d (Sum.inl j) t)) ∧
        SatisfiesRotorSpeedSafety ω ωMax t₀ ∧
        SatisfiesTrackingSafety r r_d δ t₀ ∧
        (∀ t ≥ t₀, ∀ i k : AgentIdx 2, i ≠ k → r i t ≠ r k t) := by
  let Q : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun _ _ ↦ 1
  let d : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![t, 0, 0]
  let r_d : AgentIdx 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i t ↦ homogeneousDeform Q d 0 t (embedXY (witnessRefPlanar i))
  let err : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 8, 0, 0]
  let r : AgentIdx 2 → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t ↦ r_d i t + err
  let ω : AgentIdx 2 → Fin 4 → ℝ → ℝ := fun _ _ _ ↦ 5
  have hTrack : SatisfiesTrackingSafety r r_d (1 / 4) 0 := by
    intro i t _
    have hnorm : ‖err‖ = 1 / 8 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num [err]
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    simpa [r, hnorm] using (by norm_num : (1 / 8 : ℝ) < 1 / 4)
  have hCol : ∀ t ≥ (0 : ℝ), ∀ i k : AgentIdx 2, i ≠ k → r i t ≠ r k t := by
    refine collisionFree_of_homogeneousDeform (r₀ := fun i ↦ embedXY (witnessRefPlanar i))
      (c := 1) (d₀ := 1) (fun _ _ ↦ rfl) zero_le_one (fun _ _ v ↦ ?_)
      (fun i k hik ↦ witnessRefPlanar_dist_ge_one hik) (by norm_num) hTrack
    simp [Q]
  have hfd : ∀ i : Fin 2, ∀ t : ℝ,
      followerDesiredPos (fun a ↦ barycentricWeights witnessLeaders (witnessFollowers a))
        (fun j s ↦ r_d (Sum.inl j) s) i t = r_d (Sum.inr i) t := fun _ _ ↦
    followerDesiredPos_eq_homogeneousDeform (rL₀ := witnessLeaders) (rF₀ := witnessFollowers)
      (fun _ ↦ rfl) affineIndependent_witnessLeaders rfl
  refine ⟨witnessDigraph, witnessNbr, Q, d, r, r_d, ω, 10, 1 / 4, 0,
    isCooperativeLocalizationGraph_witnessDigraph, isFollowerInNeighborMap_witnessNbr,
    affineIndependent_witnessLeaders, barycentricWeights_witnessFollowers_pos,
    fun _ _ ↦ rfl, hfd, fun i t ↦ ?_, fun _ _ _ _ ↦ by norm_num [ω], hTrack, hCol⟩
  rw [← hfd i t]
  exact followerDesiredPos_mem_convexHull
    (fun j ↦ le_of_lt (barycentricWeights_witnessFollowers_pos i j))
    (sum_barycentricWeights_eq_one affineIndependent_witnessLeaders (witnessFollowers i))

/-- Negative benchmark checks: collinear leaders, exterior point, and `⊥`/`⊤` digraphs. -/
theorem witness_negative_benchmarks :
    (let col : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
        ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![2, 0]];
      (barycentricRefMatrix col).det = 0 ∧ ¬ AffineIndependent ℝ col) ∧
      (let extPt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 6];
      barycentricWeights witnessLeaders extPt 0 < 0 ∧
        extPt ∉ convexHull ℝ (Set.range witnessLeaders)) ∧
      (¬ IsCooperativeLocalizationGraph (⊥ : Digraph (AgentIdx 1)) ∧
        ¬ IsCooperativeLocalizationGraph (⊤ : Digraph (AgentIdx 1))) := by
  have hwt : barycentricWeights witnessLeaders (WithLp.toLp 2 ![6, 6]) = ![-1, 1, 1] := by
    refine barycentricWeights_witness_eq ?_
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, witnessLeaders]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨fun h ↦ h.1 0, fun h ↦ h.2.1 0 trivial⟩⟩
  · rw [Matrix.det_fin_three]; norm_num
  · rw [← det_barycentricRefMatrix_ne_zero_iff_affineIndependent, not_not, Matrix.det_fin_three]
    norm_num
  · rw [hwt]; norm_num
  · rw [mem_convexHull_iff_nonneg_barycentricWeights affineIndependent_witnessLeaders]
    intro hge; linarith [show (-1 : ℝ) ≥ 0 by simpa [hwt] using hge 0]

end Witnesses

attribute [nolint defsWithUnderscore] AgentIdx leaderIdx followerIdx agentIdxEquiv
  IsCooperativeLocalizationGraph IsFollowerInNeighborMap followerInNeighbors embedXY
  embedXYLinearIsometry barycentricRefMatrix barycentricWeights leaderAffineBasis
  homogeneousDeform followerDesiredPos SatisfiesRotorSpeedSafety SatisfiesTrackingSafety
  witnessLeaders witnessFollowers witnessRefPlanar witnessDigraph witnessNbr

end Papers.arxiv_2111_05821

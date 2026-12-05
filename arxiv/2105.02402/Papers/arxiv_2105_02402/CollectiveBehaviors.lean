module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Du, Deyuan Meng, Mingjun Du,
   "Characterization of Collective Behaviors for Directed Signed Networks", arXiv:2105.02402 (v1),
   https://arxiv.org/abs/2105.02402. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02402.Preliminaries
public import Papers.arxiv_2105_02402.RightEigenvector
public import Papers.arxiv_2105_02402.SemisimpleProjection
public import Papers.arxiv_2105_02402.SpectralDichotomy

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Collective Behaviors and Algebraic Criteria for Directed Signed Networks

This module formalizes the collective-behavior predicates from Section III and the main algebraic
criteria from Section V of `arXiv:2105.02402v1` under standard Lean axioms:

1. **Section III collective behavior predicates and eq. (7)**:
   `SignedDigraph.ReachesBipartiteConsensus`, `SignedDigraph.ReachesIntervalBipartiteConsensus`,
   `SignedDigraph.ReachesBipartiteContainmentTracking`, and `SignedDigraph.ReachesStateStability`,
   together with the rank-1 terminal-state limit formula (eq. (7)).
2. **Quasi-strongly connected criteria (Theorem 2, Theorem 4, Corollary 2, unsigned corollary)**:
   explicit terminal-state convergence (eq. (12)) under `C1 ∨ C2` and state stability under `C3`
   (Theorem 2), sufficiency and repaired sharp criteria excluding state stability for interval
   bipartite consensus and bipartite consensus together with verbatim state-stability equivalence
   `ReachesStateStability ↔ G.laplacian.det ≠ 0` (Theorem 4), and the interval-vs-bipartite
   criterion under `det L = 0` (Corollary 2).
3. **Arbitrary directed topologies (Theorem 5)**:
   leader strongly connected component decomposition (`LeaderComp`) plus follower block
   lower-triangular lifting yields a global zero-spectral projector `P` of `G.laplacian` for any
   finite signed digraph `G`, establishing unconditional bipartite containment tracking
   `G.ReachesBipartiteContainmentTracking`, verbatim state-stability equivalence
   `G.ReachesStateStability ↔ ∀ i, G.IsStructurallyUnbalancedNode i`, and the repaired sharp
   bipartite containment tracking equivalence excluding state stability.

## Main declarations

* `Papers.arxiv_2105_02402.SignedDigraph.ReachesBipartiteConsensus`,
  `Papers.arxiv_2105_02402.SignedDigraph.ReachesIntervalBipartiteConsensus`,
  `Papers.arxiv_2105_02402.SignedDigraph.ReachesBipartiteContainmentTracking`,
  `Papers.arxiv_2105_02402.SignedDigraph.ReachesStateStability`.
* `Papers.arxiv_2105_02402.SignedDigraph.tendsto_trajectory_eq7`,
  `Papers.arxiv_2105_02402.SignedDigraph.theorem2_eq12`,
  `Papers.arxiv_2105_02402.SignedDigraph.theorem2`.
* `Papers.arxiv_2105_02402.SignedDigraph.theorem4_part1_interval_of_det_eq_zero`,
  `Papers.arxiv_2105_02402.SignedDigraph.theorem4_part1_bipartite_of_det_eq_zero`,
  `Papers.arxiv_2105_02402.SignedDigraph.theorem4_part1_sharp`,
  `Papers.arxiv_2105_02402.SignedDigraph.theorem4_part2`,
  `Papers.arxiv_2105_02402.SignedDigraph.corollary2`.
* `Papers.arxiv_2105_02402.SignedDigraph.exists_isZeroSpectralProjector`,
  `Papers.arxiv_2105_02402.SignedDigraph.theorem5_reachesBipartiteContainmentTracking`,
  `Papers.arxiv_2105_02402.SignedDigraph.theorem5_part2`,
  `Papers.arxiv_2105_02402.SignedDigraph.theorem5_part1_sharp`.

## Source correspondence

* Section III (`duwen-v11.tex`, lines 271–295, eq. (7)): collective behavior definitions and rank-1
  terminal limit formula.
* Section V (`duwen-v11.tex`, lines 433–569, Theorem 2, eq. (12), Theorem 4, Remark on unsigned
  networks, Corollary 2, Theorem 5).

## Formalization Notes

* Theorem 2 (`duwen-v11.tex`, line 434) writes "$n$ rooted nodes" in prose where the split
  eq. (12) uses $m$ rooted nodes.
* Theorem 4(1) and Theorem 5(1) (`duwen-v11.tex`, lines 485–486 and 535): necessity directions
  fail on state-stable networks (`θ ≡ 0` satisfies both consensus and containment inequalities);
  sharp criteria require `¬ G.ReachesStateStability`.
* Theorem 5 proof (`duwen-v11.tex`, eq. (13), lines 517–528): an arbitrary non-QSC digraph need not
  decompose into disconnected QSC blocks; formalized here via leader SCC decomposition plus block
  lower-triangular follower lifting.
-/

public section

namespace Papers.arxiv_2105_02402

open Filter
open scoped Matrix Topology

namespace SignedDigraph

/-! ### Part 1: Section III Collective Behaviors and Eq. (7) -/

section CollectiveDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Bipartite consensus: for every initial state `x₀`, `G.trajectory x₀` converges to a terminal
state `θ` whose coordinates have equal modulus `|θ i| = |θ j|`. -/
@[expose] def ReachesBipartiteConsensus (G : SignedDigraph V) : Prop :=
  ∀ x₀ : V → ℝ, ∃ θ : V → ℝ,
    Tendsto (G.trajectory x₀) atTop (𝓝 θ) ∧ ∀ i j : V, |θ i| = |θ j|

/-- Definitional unfolding of `SignedDigraph.ReachesBipartiteConsensus`. -/
theorem reachesBipartiteConsensus_def (G : SignedDigraph V) :
    G.ReachesBipartiteConsensus =
      (∀ x₀ : V → ℝ, ∃ θ : V → ℝ,
        Tendsto (G.trajectory x₀) atTop (𝓝 θ) ∧ ∀ i j : V, |θ i| = |θ j|) :=
  rfl

/-- Characterization of `SignedDigraph.ReachesBipartiteConsensus`. -/
@[simp, grind =] theorem reachesBipartiteConsensus_iff (G : SignedDigraph V) :
    G.ReachesBipartiteConsensus ↔
      ∀ x₀ : V → ℝ, ∃ θ : V → ℝ,
        Tendsto (G.trajectory x₀) atTop (𝓝 θ) ∧ ∀ i j : V, |θ i| = |θ j| :=
  Iff.rfl

/-- Interval bipartite consensus: for every initial state `x₀`, `G.trajectory x₀` converges to a
terminal state `θ` for which there exists `θbar : ℝ` with `θ i ∈ {-θbar, θbar}` on rooted nodes
and `θ i ∈ [-θbar, θbar]` on non-rooted nodes. -/
@[expose] def ReachesIntervalBipartiteConsensus (G : SignedDigraph V) : Prop :=
  ∀ x₀ : V → ℝ, ∃ θ : V → ℝ, ∃ θbar : ℝ,
    Tendsto (G.trajectory x₀) atTop (𝓝 θ) ∧
      (∀ i : V, G.IsRootedNode i → θ i = -θbar ∨ θ i = θbar) ∧
      (∀ i : V, ¬ G.IsRootedNode i → θ i ∈ Set.Icc (-θbar) θbar)

/-- Definitional unfolding of `SignedDigraph.ReachesIntervalBipartiteConsensus`. -/
theorem reachesIntervalBipartiteConsensus_def (G : SignedDigraph V) :
    G.ReachesIntervalBipartiteConsensus =
      (∀ x₀ : V → ℝ, ∃ θ : V → ℝ, ∃ θbar : ℝ,
        Tendsto (G.trajectory x₀) atTop (𝓝 θ) ∧
          (∀ i : V, G.IsRootedNode i → θ i = -θbar ∨ θ i = θbar) ∧
          (∀ i : V, ¬ G.IsRootedNode i → θ i ∈ Set.Icc (-θbar) θbar)) :=
  rfl

/-- Characterization of `SignedDigraph.ReachesIntervalBipartiteConsensus`. -/
@[simp, grind =] theorem reachesIntervalBipartiteConsensus_iff (G : SignedDigraph V) :
    G.ReachesIntervalBipartiteConsensus ↔
      ∀ x₀ : V → ℝ, ∃ θ : V → ℝ, ∃ θbar : ℝ,
        Tendsto (G.trajectory x₀) atTop (𝓝 θ) ∧
          (∀ i : V, G.IsRootedNode i → θ i = -θbar ∨ θ i = θbar) ∧
          (∀ i : V, ¬ G.IsRootedNode i → θ i ∈ Set.Icc (-θbar) θbar) :=
  Iff.rfl

/-- Bipartite containment tracking: for every initial state `x₀`, `G.trajectory x₀` converges to
a terminal state `θ` satisfying `θ i ∈ ⋃ j ∈ G.leaderSet, [-|θ j|, |θ j|]` for every node `i`. -/
@[expose] def ReachesBipartiteContainmentTracking (G : SignedDigraph V) : Prop :=
  ∀ x₀ : V → ℝ, ∃ θ : V → ℝ,
    Tendsto (G.trajectory x₀) atTop (𝓝 θ) ∧
      ∀ i : V, ∃ j ∈ G.leaderSet, θ i ∈ Set.Icc (-|θ j|) |θ j|

/-- Definitional unfolding of `SignedDigraph.ReachesBipartiteContainmentTracking`. -/
theorem reachesBipartiteContainmentTracking_def (G : SignedDigraph V) :
    G.ReachesBipartiteContainmentTracking =
      (∀ x₀ : V → ℝ, ∃ θ : V → ℝ,
        Tendsto (G.trajectory x₀) atTop (𝓝 θ) ∧
          ∀ i : V, ∃ j ∈ G.leaderSet, θ i ∈ Set.Icc (-|θ j|) |θ j|) :=
  rfl

/-- Characterization of `SignedDigraph.ReachesBipartiteContainmentTracking`. -/
@[simp, grind =] theorem reachesBipartiteContainmentTracking_iff (G : SignedDigraph V) :
    G.ReachesBipartiteContainmentTracking ↔
      ∀ x₀ : V → ℝ, ∃ θ : V → ℝ,
        Tendsto (G.trajectory x₀) atTop (𝓝 θ) ∧
          ∀ i : V, ∃ j ∈ G.leaderSet, θ i ∈ Set.Icc (-|θ j|) |θ j| :=
  Iff.rfl

/-- State stability: for every initial state `x₀`, `G.trajectory x₀` converges to `0`. -/
@[expose] def ReachesStateStability (G : SignedDigraph V) : Prop :=
  ∀ x₀ : V → ℝ, Tendsto (G.trajectory x₀) atTop (𝓝 0)

/-- Definitional unfolding of `SignedDigraph.ReachesStateStability`. -/
theorem reachesStateStability_def (G : SignedDigraph V) :
    G.ReachesStateStability = (∀ x₀ : V → ℝ, Tendsto (G.trajectory x₀) atTop (𝓝 0)) :=
  rfl

/-- Characterization of `SignedDigraph.ReachesStateStability`. -/
@[simp, grind =] theorem reachesStateStability_iff (G : SignedDigraph V) :
    G.ReachesStateStability ↔ ∀ x₀ : V → ℝ, Tendsto (G.trajectory x₀) atTop (𝓝 0) :=
  Iff.rfl

/-- State stability trivially implies bipartite consensus (with terminal limit `θ = 0`). -/
theorem ReachesStateStability.reachesBipartiteConsensus {G : SignedDigraph V}
    (h : G.ReachesStateStability) : G.ReachesBipartiteConsensus :=
  fun x₀ ↦ ⟨0, h x₀, fun _ _ ↦ rfl⟩

/-- State stability trivially implies interval bipartite consensus (with `θ = 0`, `θbar = 0`). -/
theorem ReachesStateStability.reachesIntervalBipartiteConsensus {G : SignedDigraph V}
    (h : G.ReachesStateStability) : G.ReachesIntervalBipartiteConsensus :=
  fun x₀ ↦ ⟨0, 0, h x₀, fun _ _ ↦ Or.inr rfl, fun _ _ ↦ by simp⟩

/-- State stability trivially implies bipartite containment tracking on any nonempty finite
digraph (with `θ = 0`). -/
theorem ReachesStateStability.reachesBipartiteContainmentTracking {G : SignedDigraph V}
    (h : G.ReachesStateStability) : G.ReachesBipartiteContainmentTracking := by
  intro x₀
  refine ⟨0, h x₀, fun i ↦ ?_⟩
  have : Nonempty V := ⟨i⟩
  obtain ⟨l, hl⟩ := G.leaderSet_nonempty
  exact ⟨l, hl, by simp⟩

/-- If `-G.laplacian` is Hurwitz stable, then `G.ReachesStateStability` holds. -/
theorem reachesStateStability_of_isHurwitzStable_neg_laplacian {G : SignedDigraph V}
    (hH : (-G.laplacian).IsHurwitzStable) : G.ReachesStateStability := by
  intro x₀
  have hP := isZeroSpectralProjector_zero_of_isHurwitzStable hH
  simpa only [Matrix.zero_mulVec] using
    G.tendsto_trajectory_of_isZeroSpectralProjector hP x₀

/-- **Equation (7)** via spectral projector: when `rankOneSpectralProjector ξ η` is the zero
spectral projector of `G.laplacian`, `G.trajectory x₀ → ((η ⬝ᵥ x₀) / (η ⬝ᵥ ξ)) • ξ`. -/
theorem tendsto_trajectory_eq7 {G : SignedDigraph V} {ξ η : V → ℝ}
    (hP : IsZeroSpectralProjector G.laplacian (rankOneSpectralProjector ξ η)) (x₀ : V → ℝ) :
    Tendsto (G.trajectory x₀) atTop (𝓝 (((η ⬝ᵥ x₀) / (η ⬝ᵥ ξ)) • ξ)) :=
  tendsto_exp_neg_smul_mulVec_rankOne hP x₀

/-- **Equation (7)** from a left/right zero-eigenvector pair `(ξ, η)` with `η ⬝ᵥ ξ ≠ 0` on a
quasi-strongly connected signed digraph satisfying `C1 ∨ C2`. -/
theorem tendsto_trajectory_eq7_of_eigenvectors {G : SignedDigraph V}
    (hQSC : G.IsQuasiStronglyConnected) (hC12 : G.SatisfiesC1 ∨ G.SatisfiesC2)
    {ξ η : V → ℝ} (hξ : G.laplacian *ᵥ ξ = 0) (hη : η ᵥ* G.laplacian = 0)
    (hdot : η ⬝ᵥ ξ ≠ 0) (x₀ : V → ℝ) :
    Tendsto (G.trajectory x₀) atTop (𝓝 (((η ⬝ᵥ x₀) / (η ⬝ᵥ ξ)) • ξ)) := by
  obtain ⟨ξ₀, η₀, _, _, hdot₀, _, _, _, hker₀, _, _, _⟩ :=
    IsQuasiStronglyConnected.exists_spectral_pair hQSC hC12
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ hdot (by simp [h0])
  obtain ⟨c₀, hc₀⟩ := (hker₀ ξ).mp hξ
  have hc₀_ne : c₀ ≠ 0 := fun hc ↦ hξ_ne (by simp [hc₀, hc])
  have hker_ξ : ∀ v : V → ℝ, G.laplacian *ᵥ v = 0 → ∃ c : ℝ, v = c • ξ := by
    intro v hv
    obtain ⟨c₁, hc₁⟩ := (hker₀ v).mp hv
    refine ⟨c₁ / c₀, ?_⟩
    rw [hc₁, hc₀, smul_smul, div_mul_cancel₀ _ hc₀_ne]
  have hP : IsZeroSpectralProjector G.laplacian (rankOneSpectralProjector ξ η) :=
    isZeroSpectralProjector_rankOne_of_real_ker hξ hη hdot
      (fun z hz hzne ↦ G.re_pos_of_aeval_charpoly_eq_zero hz hzne) hker_ξ
  exact G.tendsto_trajectory_eq7 hP x₀

end CollectiveDefs

/-! ### Part 2: Quasi-Strongly Connected Theorems (Theorem 2, Theorem 4, Corollary 2) -/

section QSCTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma dotProduct_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (u v : β → ℝ) : (u ∘ e) ⬝ᵥ (v ∘ e) = u ⬝ᵥ v := by
  simp only [dotProduct, Function.comp_apply]
  exact e.sum_comp fun a ↦ u a * v a

/-- **Theorem 2 (Part 1, eq. (12))**: under a standard rooted split `m ≤ n` with balancing sign
vector `σ` on `G.rootedSubgraph m hm`, `G.trajectory x₀` converges explicitly to the closed-form
vector eq. (12). -/
theorem theorem2_eq12 {n : ℕ} {G : SignedDigraph (Fin n)} {m : ℕ} {hm : m ≤ n}
    (hQSC : G.IsQuasiStronglyConnected) (hsplit : G.IsStandardRootedSplit m hm)
    {σ : Fin m → ℝ} (hσ : IsSignVector σ)
    (hbal : ∀ i j, σ i * (G.rootedSubgraph m hm).adjWeight i j * σ j =
      |(G.rootedSubgraph m hm).adjWeight i j|)
    (x₀ : Fin n → ℝ) :
    let Lr := (G.rootedSubgraph m hm).laplacian
    let LnrB := (G.nonRootedSubgraph m hm).laplacian + G.inDegreeFromRootsDiag m hm
    let num : ℝ := ∑ i : Fin m,
      σ i * Lr.principalMinor (Finset.univ.erase i) * x₀ (finSplitEquiv m hm (Sum.inl i))
    let den : ℝ := ∑ i : Fin m, Lr.principalMinor (Finset.univ.erase i)
    let θ : Fin n → ℝ := fun k ↦
      (Sum.elim (fun i ↦ (num / den) * σ i)
        (fun j ↦ -(num / den) * ((G.cramerPhi m hm σ j).det / LnrB.det)))
        ((finSplitEquiv m hm).symm k)
    Tendsto (G.trajectory x₀) atTop (𝓝 θ) := by
  dsimp only
  set Lr := (G.rootedSubgraph m hm).laplacian
  set LnrB := (G.nonRootedSubgraph m hm).laplacian + G.inDegreeFromRootsDiag m hm
  set ξ := G.splitRightEigenvector m hm σ
  set η := G.splitLeftEigenvector m hm σ
  obtain ⟨_, _, hP⟩ := isZeroSpectralProjector_split hQSC hsplit hσ hbal
  have hlim := G.tendsto_trajectory_eq7 hP x₀
  have hηx : η ⬝ᵥ x₀ = ∑ i : Fin m,
      σ i * Lr.principalMinor (Finset.univ.erase i) * x₀ (finSplitEquiv m hm (Sum.inl i)) := by
    rw [← dotProduct_comp_equiv (finSplitEquiv m hm)]
    dsimp only [η]
    simp only [dotProduct, Fintype.sum_sum_type, Function.comp_apply, splitLeftEigenvector_inl,
      splitLeftEigenvector_inr, zero_mul, Finset.sum_const_zero, add_zero,
      IsStronglyConnected.leftZeroVec_apply]
    rfl
  have hηξ : η ⬝ᵥ ξ = ∑ i : Fin m, Lr.principalMinor (Finset.univ.erase i) := by
    rw [← dotProduct_comp_equiv (finSplitEquiv m hm)]
    dsimp only [η, ξ]
    simp only [dotProduct, Fintype.sum_sum_type, Function.comp_apply, splitLeftEigenvector_inl,
      splitLeftEigenvector_inr, zero_mul, Finset.sum_const_zero, add_zero,
      splitRightEigenvector_inl, IsStronglyConnected.leftZeroVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc σ i * Lr.principalMinor (Finset.univ.erase i) * σ i
      _ = (σ i * σ i) * Lr.principalMinor (Finset.univ.erase i) := by ring
      _ = Lr.principalMinor (Finset.univ.erase i) := by rw [hσ.mul_self i, one_mul]
  have hvec : ((η ⬝ᵥ x₀) / (η ⬝ᵥ ξ)) • ξ = fun k ↦
      (Sum.elim (fun i ↦ ((∑ i : Fin m, σ i * Lr.principalMinor (Finset.univ.erase i) *
        x₀ (finSplitEquiv m hm (Sum.inl i))) /
        (∑ i : Fin m, Lr.principalMinor (Finset.univ.erase i))) * σ i)
        (fun j ↦ -((∑ i : Fin m, σ i * Lr.principalMinor (Finset.univ.erase i) *
          x₀ (finSplitEquiv m hm (Sum.inl i))) /
          (∑ i : Fin m, Lr.principalMinor (Finset.univ.erase i))) *
          ((G.cramerPhi m hm σ j).det / LnrB.det))) ((finSplitEquiv m hm).symm k) := by
    ext k
    rw [Pi.smul_apply, smul_eq_mul, hηx, hηξ]
    set c : ℝ := (∑ i : Fin m, σ i * Lr.principalMinor (Finset.univ.erase i) *
      x₀ (finSplitEquiv m hm (Sum.inl i))) / (∑ i : Fin m, Lr.principalMinor (Finset.univ.erase i))
    have hk_eq : k = finSplitEquiv m hm ((finSplitEquiv m hm).symm k) := by simp
    cases hsymm : (finSplitEquiv m hm).symm k with
    | inl i =>
      have hk' : k = finSplitEquiv m hm (Sum.inl i) := by simpa [hsymm] using hk_eq
      dsimp only [ξ]
      rw [hk', G.splitRightEigenvector_inl m hm σ i, Sum.elim_inl]
    | inr j =>
      have hk' : k = finSplitEquiv m hm (Sum.inr j) := by simpa [hsymm] using hk_eq
      dsimp only [ξ]
      rw [hk', G.splitRightEigenvector_inr m hm σ j, Sum.elim_inr]
      change c * (-(G.cramerPhi m hm σ j).det / LnrB.det) =
        -c * ((G.cramerPhi m hm σ j).det / LnrB.det)
      ring
  rwa [hvec] at hlim

/-- **Theorem 2**: on a quasi-strongly connected signed digraph under a standard rooted split,
(1) `C1 ∨ C2` implies explicit convergence (eq. (12)) with a balancing sign vector `σ` on the
rooted subgraph, and (2) `C3` implies `G.ReachesStateStability`. -/
theorem theorem2 {n : ℕ} {G : SignedDigraph (Fin n)} {m : ℕ} {hm : m ≤ n}
    (hQSC : G.IsQuasiStronglyConnected) (hsplit : G.IsStandardRootedSplit m hm) :
    ((G.SatisfiesC1 ∨ G.SatisfiesC2) →
      ∃ σ : Fin m → ℝ, IsSignVector σ ∧
        (∀ i j, σ i * (G.rootedSubgraph m hm).adjWeight i j * σ j =
          |(G.rootedSubgraph m hm).adjWeight i j|) ∧
        ∀ x₀ : Fin n → ℝ,
          let Lr := (G.rootedSubgraph m hm).laplacian
          let LnrB := (G.nonRootedSubgraph m hm).laplacian + G.inDegreeFromRootsDiag m hm
          let num : ℝ := ∑ i : Fin m,
            σ i * Lr.principalMinor (Finset.univ.erase i) * x₀ (finSplitEquiv m hm (Sum.inl i))
          let den : ℝ := ∑ i : Fin m, Lr.principalMinor (Finset.univ.erase i)
          let θ : Fin n → ℝ := fun k ↦
            (Sum.elim (fun i ↦ (num / den) * σ i)
              (fun j ↦ -(num / den) * ((G.cramerPhi m hm σ j).det / LnrB.det)))
              ((finSplitEquiv m hm).symm k)
          Tendsto (G.trajectory x₀) atTop (𝓝 θ)) ∧
      (G.SatisfiesC3 → G.ReachesStateStability) := by
  constructor
  · intro hC12
    have hbal_r : (G.rootedSubgraph m hm).IsStructurallyBalanced :=
      (satisfiesC1_or_satisfiesC2_iff_isStructurallyBalanced_rootedSubgraph hsplit).mp hC12
    obtain ⟨σ, hσ, hbal⟩ :=
      (G.rootedSubgraph m hm).isStructurallyBalanced_iff_exists_signVector.mp hbal_r
    exact ⟨σ, hσ, hbal, fun x₀ ↦ theorem2_eq12 hQSC hsplit hσ hbal x₀⟩
  · intro hC3
    have hR2 : G.SatisfiesR2 := (lemma1_satisfiesR2_iff hQSC).mpr hC3
    exact reachesStateStability_of_isHurwitzStable_neg_laplacian
      ((satisfiesR2_iff_isHurwitzStable_neg G).mp hR2)

/-- Remark on unsigned networks (`duwen-v11.tex`, lines 501–504): any quasi-strongly connected
unsigned digraph (`0 ≤ adjWeight`) satisfies `C1 ∨ C2` with `ξ = 1` and reaches ordinary
consensus. -/
theorem IsQuasiStronglyConnected.isNonnegUnsigned_reachesConsensus {G : SignedDigraph V}
    (hQSC : G.IsQuasiStronglyConnected) (hG : G.IsNonnegUnsigned) :
    ∀ x₀ : V → ℝ, ∃ c : ℝ, Tendsto (G.trajectory x₀) atTop (𝓝 fun _ ↦ c) := by
  have hbal : G.IsStructurallyBalanced :=
    G.isStructurallyBalanced_iff_exists_signVector.mpr ⟨fun _ ↦ 1, isSignVector_one, fun i j ↦ by
      simp [abs_of_nonneg (hG i j)]⟩
  have hC12 : G.SatisfiesC1 ∨ G.SatisfiesC2 :=
    (satisfiesC1_or_satisfiesC2_iff_induce_rootedSet G).mpr (hbal.induce G.rootedSet)
  obtain ⟨ξ, η, _, _, hdot, _, _, _, hker, hP, hbal_node, _⟩ :=
    IsQuasiStronglyConnected.exists_spectral_pair hQSC hC12
  have hL1 : G.laplacian *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 := hG.laplacian_mulVec_one
  obtain ⟨d, hd⟩ := (hker (fun _ ↦ 1)).mp hL1
  have h1r : d ≠ 0 := by
    intro hd0
    obtain ⟨r, _⟩ := hQSC
    have h0 : (1 : ℝ) = 0 := by simpa [hd0] using congrFun hd r
    exact one_ne_zero h0
  intro x₀
  let α : ℝ := ((η ⬝ᵥ x₀) / (η ⬝ᵥ ξ)) / d
  refine ⟨α, ?_⟩
  have hlim := G.tendsto_trajectory_eq7 hP x₀
  have hconst : ((η ⬝ᵥ x₀) / (η ⬝ᵥ ξ)) • ξ = fun _ : V ↦ α := by
    ext i
    have hi : (1 : ℝ) = d * ξ i := by simpa using congrFun hd i
    have hxi : ξ i = d⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
    simp [α, Pi.smul_apply, smul_eq_mul, hxi, div_eq_mul_inv]
  rwa [hconst] at hlim

/-- **Theorem 4 (Part 1, interval consensus sufficiency)**: on a quasi-strongly connected signed
digraph, `G.laplacian.det = 0` implies `G.ReachesIntervalBipartiteConsensus`. -/
theorem theorem4_part1_interval_of_det_eq_zero {G : SignedDigraph V}
    (hQSC : G.IsQuasiStronglyConnected) (hdet : G.laplacian.det = 0) :
    G.ReachesIntervalBipartiteConsensus := by
  have hC12 : G.SatisfiesC1 ∨ G.SatisfiesC2 :=
    (isQuasiStronglyConnected_det_eq_zero_iff hQSC).1.mpr hdet
  obtain ⟨ξ, η, _, _, _, hall_root, hall_le, _, _, hP, _, _⟩ :=
    IsQuasiStronglyConnected.exists_spectral_pair hQSC hC12
  intro x₀
  set c : ℝ := (η ⬝ᵥ x₀) / (η ⬝ᵥ ξ)
  refine ⟨c • ξ, |c|, G.tendsto_trajectory_eq7 hP x₀, ?_, ?_⟩
  · intro i hi
    rcases (abs_eq zero_le_one).mp (hall_root i hi) with hpos | hneg <;>
      rcases le_total 0 c with hc | hc
    · rw [Pi.smul_apply, smul_eq_mul, hpos, abs_of_nonneg hc]
      exact Or.inr (by ring)
    · rw [Pi.smul_apply, smul_eq_mul, hpos, abs_of_nonpos hc]
      exact Or.inl (by ring)
    · rw [Pi.smul_apply, smul_eq_mul, hneg, abs_of_nonneg hc]
      exact Or.inl (by ring)
    · rw [Pi.smul_apply, smul_eq_mul, hneg, abs_of_nonpos hc]
      exact Or.inr (by ring)
  · intro i _
    rw [Set.mem_Icc, ← abs_le, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg c) (hall_le i)

/-- **Theorem 4 (Part 1, bipartite consensus under `det L = 0`)**: when `G` is quasi-strongly
connected and `G.laplacian.det = 0`, for any normalized right zero-eigenvector `ξ`,
`G.ReachesBipartiteConsensus` holds if and only if `|ξ i| = 1` for all `i`. -/
theorem theorem4_part1_bipartite_iff_of_det_eq_zero {G : SignedDigraph V}
    (hQSC : G.IsQuasiStronglyConnected) (hdet : G.laplacian.det = 0)
    {ξ : V → ℝ} (hξ : G.laplacian *ᵥ ξ = 0) (hr : ∃ r ∈ G.rootedSet, |ξ r| = 1) :
    G.ReachesBipartiteConsensus ↔ ∀ i : V, |ξ i| = 1 := by
  have hC12 : G.SatisfiesC1 ∨ G.SatisfiesC2 :=
    (isQuasiStronglyConnected_det_eq_zero_iff hQSC).1.mpr hdet
  obtain ⟨ξ₀, η₀, _, _, hdot₀, hall_root₀, _, _, hker₀, hP₀, _, _⟩ :=
    IsQuasiStronglyConnected.exists_spectral_pair hQSC hC12
  obtain ⟨r₀, hr₀, hr₀_abs⟩ := hr
  obtain ⟨c₀, hc₀⟩ := (hker₀ ξ).mp hξ
  have hc₀_abs : |c₀| = 1 := by
    have hr_val := congrFun hc₀ r₀
    rw [Pi.smul_apply, smul_eq_mul] at hr_val
    have hr₀_eq : |ξ r₀| = |c₀| * |ξ₀ r₀| := by rw [hr_val, abs_mul]
    rwa [hr₀_abs, hall_root₀ r₀ hr₀, mul_one, eq_comm] at hr₀_eq
  have habs_eq : ∀ i : V, |ξ i| = |ξ₀ i| := fun i ↦ by
    have hi := congrFun hc₀ i
    rw [hi, Pi.smul_apply, smul_eq_mul, abs_mul, hc₀_abs, one_mul]
  constructor
  · intro hBC i
    obtain ⟨θ, hlim, heq⟩ := hBC ξ₀
    have hconst : Tendsto (G.trajectory ξ₀) atTop (𝓝 ξ₀) := by
      simpa only [rankOneSpectralProjector_mulVec_self hdot₀.ne'] using
        G.tendsto_trajectory_of_isZeroSpectralProjector hP₀ ξ₀
    have hθ_eq : θ = ξ₀ := tendsto_nhds_unique hlim hconst
    rw [hθ_eq] at heq
    rw [habs_eq i, heq i r₀, hall_root₀ r₀ hr₀]
  · intro hall1 x₀
    refine ⟨((η₀ ⬝ᵥ x₀) / (η₀ ⬝ᵥ ξ₀)) • ξ₀, G.tendsto_trajectory_eq7 hP₀ x₀, fun i j ↦ ?_⟩
    have hi1 : |ξ₀ i| = 1 := habs_eq i ▸ hall1 i
    have hj1 : |ξ₀ j| = 1 := habs_eq j ▸ hall1 j
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, hi1, hj1]

/-- **Theorem 4 (Part 1, bipartite consensus sufficiency)**: on a quasi-strongly connected signed
digraph, `G.laplacian.det = 0` together with `∀ i, |ξ i| = 1` for a normalized right
zero-eigenvector `ξ` implies `G.ReachesBipartiteConsensus`. -/
theorem theorem4_part1_bipartite_of_det_eq_zero {G : SignedDigraph V}
    (hQSC : G.IsQuasiStronglyConnected) (hdet : G.laplacian.det = 0)
    {ξ : V → ℝ} (hξ : G.laplacian *ᵥ ξ = 0) (hr : ∃ r ∈ G.rootedSet, |ξ r| = 1)
    (hall : ∀ i : V, |ξ i| = 1) : G.ReachesBipartiteConsensus :=
  (theorem4_part1_bipartite_iff_of_det_eq_zero hQSC hdet hξ hr).mpr hall

/-- **Theorem 4 (Part 2, verbatim equivalence)**: on a quasi-strongly connected signed digraph,
`G.ReachesStateStability ↔ G.laplacian.det ≠ 0`. -/
theorem theorem4_part2 {G : SignedDigraph V} (hQSC : G.IsQuasiStronglyConnected) :
    G.ReachesStateStability ↔ G.laplacian.det ≠ 0 := by
  constructor
  · intro hstab hdet
    have hC12 : G.SatisfiesC1 ∨ G.SatisfiesC2 :=
      (isQuasiStronglyConnected_det_eq_zero_iff hQSC).1.mpr hdet
    obtain ⟨ξ, _, hLξ, _, _, hall_root, _, _, _, _, _, _⟩ :=
      IsQuasiStronglyConnected.exists_spectral_pair hQSC hC12
    have hconst : G.trajectory ξ = fun _ : ℝ ↦ ξ :=
      funext (trajectory_eq_const_of_laplacian_mulVec_eq_zero hLξ)
    have hlim := hstab ξ
    rw [hconst] at hlim
    have hξ0 : ξ = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    obtain ⟨r, hr⟩ := hQSC
    have habs := hall_root r hr
    rw [hξ0, Pi.zero_apply, abs_zero] at habs
    norm_num at habs
  · intro hdet
    have hC3 : G.SatisfiesC3 := (isQuasiStronglyConnected_det_eq_zero_iff hQSC).2.mpr hdet
    have hR2 : G.SatisfiesR2 := (lemma1_satisfiesR2_iff hQSC).mpr hC3
    exact reachesStateStability_of_isHurwitzStable_neg_laplacian
      ((satisfiesR2_iff_isHurwitzStable_neg G).mp hR2)

/-- **Theorem 4 (Part 1, sharp repaired equivalences excluding state stability)**:
on a quasi-strongly connected signed digraph,
(a) `G.ReachesIntervalBipartiteConsensus ∧ ¬ G.ReachesStateStability ↔ G.laplacian.det = 0`; and
(b) `(G.ReachesBipartiteConsensus ∧ ¬ G.ReachesStateStability)` holds if and only if
`G.laplacian.det = 0` and there exists a normalized right zero-eigenvector `ξ` with `|ξ i| = 1`
everywhere. -/
theorem theorem4_part1_sharp {G : SignedDigraph V} (hQSC : G.IsQuasiStronglyConnected) :
    ((G.ReachesIntervalBipartiteConsensus ∧ ¬ G.ReachesStateStability) ↔ G.laplacian.det = 0) ∧
      ((G.ReachesBipartiteConsensus ∧ ¬ G.ReachesStateStability) ↔
        G.laplacian.det = 0 ∧ ∃ ξ : V → ℝ,
          G.laplacian *ᵥ ξ = 0 ∧ (∃ r ∈ G.rootedSet, |ξ r| = 1) ∧ ∀ i : V, |ξ i| = 1) := by
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨_, hnot⟩
      by_contra hne
      exact hnot ((theorem4_part2 hQSC).mpr hne)
    · intro hdet
      refine ⟨theorem4_part1_interval_of_det_eq_zero hQSC hdet, fun hstab ↦ ?_⟩
      exact ((theorem4_part2 hQSC).mp hstab) hdet
  · constructor
    · rintro ⟨hBC, hnot⟩
      have hdet : G.laplacian.det = 0 := by
        by_contra hne
        exact hnot ((theorem4_part2 hQSC).mpr hne)
      have hC12 : G.SatisfiesC1 ∨ G.SatisfiesC2 :=
        (isQuasiStronglyConnected_det_eq_zero_iff hQSC).1.mpr hdet
      obtain ⟨ξ, _, hLξ, _, _, hall_root, _, _, _, _, _, _⟩ :=
        IsQuasiStronglyConnected.exists_spectral_pair hQSC hC12
      have ⟨r, hr⟩ := hQSC
      have hr_ex : ∃ r ∈ G.rootedSet, |ξ r| = 1 := ⟨r, hr, hall_root r hr⟩
      exact ⟨hdet, ξ, hLξ, hr_ex,
        (theorem4_part1_bipartite_iff_of_det_eq_zero hQSC hdet hLξ hr_ex).mp hBC⟩
    · rintro ⟨hdet, ξ, hLξ, hr_ex, hall⟩
      refine ⟨theorem4_part1_bipartite_of_det_eq_zero hQSC hdet hLξ hr_ex hall, fun hstab ↦ ?_⟩
      exact ((theorem4_part2 hQSC).mp hstab) hdet

/-- **Corollary 2**: for a quasi-strongly connected signed digraph with `G.laplacian.det = 0`,
the system reaches interval bipartite consensus instead of bipartite consensus if and only if
`G` contains at least one structurally unbalanced node. -/
theorem corollary2 {G : SignedDigraph V} (hQSC : G.IsQuasiStronglyConnected)
    (hdet : G.laplacian.det = 0) :
    (G.ReachesIntervalBipartiteConsensus ∧ ¬ G.ReachesBipartiteConsensus) ↔
      ∃ i : V, G.IsStructurallyUnbalancedNode i := by
  have hC12 : G.SatisfiesC1 ∨ G.SatisfiesC2 :=
    (isQuasiStronglyConnected_det_eq_zero_iff hQSC).1.mpr hdet
  obtain ⟨ξ, _, hLξ, _, _, hall_root, _, _, _, _, _, hunbal_node⟩ :=
    IsQuasiStronglyConnected.exists_spectral_pair hQSC hC12
  have ⟨r, hr⟩ := hQSC
  have hr_ex : ∃ r ∈ G.rootedSet, |ξ r| = 1 := ⟨r, hr, hall_root r hr⟩
  have hIBC : G.ReachesIntervalBipartiteConsensus :=
    theorem4_part1_interval_of_det_eq_zero hQSC hdet
  have hBC_iff : G.ReachesBipartiteConsensus ↔ ∀ i : V, |ξ i| = 1 :=
    theorem4_part1_bipartite_iff_of_det_eq_zero hQSC hdet hLξ hr_ex
  constructor
  · rintro ⟨_, hnotBC⟩
    by_contra! hall_not
    have hall1 : ∀ i : V, |ξ i| = 1 := by
      intro i
      by_contra hne
      have hlt : |ξ i| < 1 := by
        obtain ⟨_, hall_le⟩ := abs_le_one_of_laplacian_mulVec_eq_zero hLξ hr_ex
        exact lt_of_le_of_ne (hall_le i) hne
      exact hall_not i ((hunbal_node i).mpr hlt)
    exact hnotBC (hBC_iff.mpr hall1)
  · rintro ⟨i, hi⟩
    refine ⟨hIBC, fun hBC ↦ ?_⟩
    have hi1 : |ξ i| = 1 := (hBC_iff.mp hBC) i
    have hilt : |ξ i| < 1 := (hunbal_node i).mp hi
    linarith

end QSCTheorems

/-! ### Part 3: Arbitrary Topologies via Leader SCC Decomposition (Theorem 5) -/

section ArbitraryTopology

private lemma maxModulus_backward_step {V : Type*} [Fintype V] [DecidableEq V]
    {H : SignedDigraph V} {v : V → ℝ} (hv : H.laplacian *ᵥ v = 0)
    {M : ℝ} (hle : ∀ k : V, |v k| ≤ M) {u w : V} (hwu : H.HasEdge u w) (hw : |v w| = M) :
    |v u| = M := by
  apply le_antisymm (hle u)
  by_contra! hlt
  have hrow : (∑ k : V, |H.adjWeight w k|) * v w =
      ∑ k ∈ Finset.univ.erase w, H.adjWeight w k * v k := by
    have h0 := congrFun hv w
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ
      (fun k ↦ H.laplacian w k * v k) (Finset.mem_univ w), laplacian_diag] at h0
    have hoff : ∑ k ∈ Finset.univ.erase w, H.laplacian w k * v k =
        -∑ k ∈ Finset.univ.erase w, H.adjWeight w k * v k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [H.laplacian_offDiag (Finset.ne_of_mem_erase hk).symm, neg_mul]
    linarith
  have hsum_eq : ∑ k ∈ Finset.univ.erase w, |H.adjWeight w k| = ∑ k : V, |H.adjWeight w k| := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ |H.adjWeight w k|) (Finset.mem_univ w),
      H.adjWeight_diag w, abs_zero, zero_add]
  have h1 : (∑ k ∈ Finset.univ.erase w, |H.adjWeight w k|) * M =
      |∑ k ∈ Finset.univ.erase w, H.adjWeight w k * v k| := by
    rw [hsum_eq, ← hrow, abs_mul, hw, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  have h2 : |∑ k ∈ Finset.univ.erase w, H.adjWeight w k * v k| ≤
      ∑ k ∈ Finset.univ.erase w, |H.adjWeight w k| * |v k| := by
    simpa only [abs_mul] using
      Finset.abs_sum_le_sum_abs (fun k ↦ H.adjWeight w k * v k) (Finset.univ.erase w)
  have hu_mem : u ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨hwu.ne, Finset.mem_univ u⟩
  have h3 : ∑ k ∈ Finset.univ.erase w, |H.adjWeight w k| * |v k| <
      (∑ k ∈ Finset.univ.erase w, |H.adjWeight w k|) * M := by
    rw [Finset.sum_mul]
    exact Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hle k) (abs_nonneg _))
      ⟨u, hu_mem, mul_lt_mul_of_pos_left hlt (abs_pos.mpr hwu)⟩
  linarith

private lemma maxModulus_backward_reflTransGen {V : Type*} [Fintype V] [DecidableEq V]
    {H : SignedDigraph V} {v : V → ℝ} (hv : H.laplacian *ᵥ v = 0)
    {M : ℝ} (hle : ∀ k : V, |v k| ≤ M) {u w : V}
    (huw : Relation.ReflTransGen H.HasEdge u w) (hw : |v w| = M) : |v u| = M := by
  induction huw using Relation.ReflTransGen.head_induction_on with
  | refl => exact hw
  | head hbc _ ih => exact maxModulus_backward_step hv hle hbc ih

private lemma sum_subtype_eq_univ_of_eq_zero {V : Type*} [Fintype V]
    {S : Set V} [Fintype S] (f : V → ℝ) (hf : ∀ x ∉ S, f x = 0) :
    (∑ k : S, f k.1) = ∑ k : V, f k := by
  classical
  have hcompl : (∑ k : V, f k) = (∑ k : S, f k.1) + ∑ k : (Sᶜ : Set V), f k.1 := by
    rw [← Equiv.sum_comp (Equiv.Set.sumCompl S) f, Fintype.sum_sum_type]
    rfl
  have hzero : (∑ k : (Sᶜ : Set V), f k.1) = 0 := Finset.sum_eq_zero fun k _ ↦ hf k.1 k.2
  rw [hzero, add_zero] at hcompl
  exact hcompl.symm

private lemma induce_laplacian_mulVec_of_hasNoExternalInEdges
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SignedDigraph V} {S : Set V} [Fintype S] [DecidableEq S]
    (hclosed : G.HasNoExternalInEdges S) (v : V → ℝ) (u : S) :
    ((G.induce S).laplacian *ᵥ (fun x : S ↦ v x.1)) u = (G.laplacian *ᵥ v) u.1 := by
  classical
  have heq_row : ∑ k : S, |(G.induce S).adjWeight u k| = ∑ k : V, |G.adjWeight u.1 k| := by
    refine sum_subtype_eq_univ_of_eq_zero (fun k ↦ |G.adjWeight u.1 k|) fun k hk ↦ ?_
    have hk_edge : ¬ G.HasEdge k u.1 := hclosed k hk u.1 u.2
    rw [hasEdge_iff, not_not] at hk_edge
    simp [hk_edge]
  change ∑ k : S, (G.induce S).laplacian u k * v k.1 = ∑ k : V, G.laplacian u.1 k * v k
  calc ∑ k : S, (G.induce S).laplacian u k * v k.1
    _ = ∑ k : S, G.laplacian u.1 k.1 * v k.1 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases huk : u = k
        · subst huk
          rw [G.laplacian_diag u.1, (G.induce S).laplacian_diag u, heq_row]
        · have huk' : u.1 ≠ k.1 := Subtype.coe_ne_coe.mpr huk
          rw [G.laplacian_offDiag huk', (G.induce S).laplacian_offDiag huk, induce_adjWeight]
    _ = ∑ k : V, G.laplacian u.1 k * v k := by
        refine sum_subtype_eq_univ_of_eq_zero (fun k ↦ G.laplacian u.1 k * v k) fun k hk ↦ ?_
        have hne : u.1 ≠ k := fun heq ↦ hk (heq ▸ u.2)
        have hk_edge : ¬ G.HasEdge k u.1 := hclosed k hk u.1 u.2
        rw [hasEdge_iff, not_not] at hk_edge
        simp [G.laplacian_offDiag hne, hk_edge]

private def leaderSetoid {V : Type*} (G : SignedDigraph V) : Setoid G.leaderSet where
  r x y := Relation.ReflTransGen G.HasEdge x.1 y.1
  iseqv :=
    { refl := fun _ ↦ Relation.ReflTransGen.refl
      symm := fun {x y} hxy ↦ by
        by_cases heq : x = y
        · subst heq; exact Relation.ReflTransGen.refl
        · have hne : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr heq
          have hp : G.HasDirectedPath x.1 y.1 :=
            ((G.eq_or_hasDirectedPath_iff_reflTransGen x.1 y.1).mpr hxy).resolve_left hne
          exact (((G.isLeader_iff_forall_parent_path y.1).mp y.2) x.1 hp).reflTransGen
      trans := fun hxy hyz ↦ hxy.trans hyz }

private abbrev LeaderComp {V : Type*} (G : SignedDigraph V) : Type _ :=
  Quotient (leaderSetoid G)

private def compSet {V : Type*} (G : SignedDigraph V) (q : LeaderComp G) : Set V :=
  {v | ∃ hv : G.IsLeader v, Quotient.mk (leaderSetoid G) ⟨v, hv⟩ = q}

private lemma compSet_eq_closedAncestorNodes {V : Type*} (G : SignedDigraph V)
    (q : LeaderComp G) :
    G.compSet q = G.closedAncestorNodes (Quotient.out q).1 := by
  ext v
  simp only [compSet, Set.mem_ofPred_eq, mem_closedAncestorNodes_iff_reflTransGen]
  constructor
  · rintro ⟨hv, hq⟩
    have hmk : Quotient.mk (leaderSetoid G) ⟨v, hv⟩ =
        Quotient.mk (leaderSetoid G) (Quotient.out q) :=
      hq.trans (Quotient.out_eq q).symm
    exact Quotient.exact hmk
  · intro hvrel
    let l := Quotient.out q
    have hv_mem : v ∈ G.closedAncestorNodes l.1 :=
      (G.mem_closedAncestorNodes_iff_reflTransGen l.1 v).mpr hvrel
    have hv_lead : G.IsLeader v :=
      ⟨G.closedAncestorNodes l.1, hv_mem, l.2.isStronglyConnected_ancestorSubgraph,
        G.hasNoExternalInEdges_closedAncestorNodes l.1⟩
    refine ⟨hv_lead, ?_⟩
    have hq : Quotient.mk (leaderSetoid G) ⟨v, hv_lead⟩ = Quotient.mk (leaderSetoid G) l :=
      Quotient.sound hvrel
    exact hq.trans (Quotient.out_eq q)

private lemma compSet_hasNoExternalInEdges {V : Type*} (G : SignedDigraph V) (q : LeaderComp G) :
    G.HasNoExternalInEdges (G.compSet q) := by
  rw [compSet_eq_closedAncestorNodes]
  exact G.hasNoExternalInEdges_closedAncestorNodes (Quotient.out q).1

private lemma compSet_isStronglyConnected {V : Type*} (G : SignedDigraph V) (q : LeaderComp G) :
    (G.induce (G.compSet q)).IsStronglyConnected := by
  have heq_set := compSet_eq_closedAncestorNodes G q
  let e : G.compSet q ≃ G.closedAncestorNodes (Quotient.out q).1 :=
    { toFun := fun x ↦ ⟨x.1, heq_set ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, heq_set.symm ▸ y.2⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have heq : G.induce (G.compSet q) = (G.ancestorSubgraph (Quotient.out q).1).reindex e := by
    ext a b; rfl
  rw [heq, isStronglyConnected_reindex_iff]
  exact (Quotient.out q).2.isStronglyConnected_ancestorSubgraph

private lemma compSet_isStructurallyUnbalanced_of_forall {V : Type*} {G : SignedDigraph V}
    (hunbal : ∀ i : V, G.IsStructurallyUnbalancedNode i) (q : LeaderComp G) :
    (G.induce (G.compSet q)).IsStructurallyUnbalanced := by
  have heq_set := compSet_eq_closedAncestorNodes G q
  let e : G.compSet q ≃ G.closedAncestorNodes (Quotient.out q).1 :=
    { toFun := fun x ↦ ⟨x.1, heq_set ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, heq_set.symm ▸ y.2⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have heq : G.induce (G.compSet q) = (G.ancestorSubgraph (Quotient.out q).1).reindex e := by
    ext a b; rfl
  rw [isStructurallyUnbalanced_iff, heq, isStructurallyBalanced_reindex_iff]
  exact hunbal (Quotient.out q).1

private lemma hasNoExternalInEdges_leaderSet {V : Type*} (G : SignedDigraph V) :
    G.HasNoExternalInEdges G.leaderSet := by
  intro j hj i hi hji
  let q : LeaderComp G := Quotient.mk (leaderSetoid G) ⟨i, hi⟩
  have hi_mem : i ∈ G.compSet q := ⟨hi, rfl⟩
  have hj_not : j ∉ G.compSet q := fun h ↦ hj h.1
  exact compSet_hasNoExternalInEdges G q j hj_not i hi_mem hji

private lemma exists_edge_from_leader_and_reflTransGen_follower {V : Type*} [Finite V]
    {G : SignedDigraph V} (f : G.followerSet) :
    ∃ (l : G.leaderSet) (u : G.followerSet),
      G.HasEdge l.1 u.1 ∧ Relation.ReflTransGen (G.induce G.followerSet).HasEdge u f := by
  obtain ⟨r, hr, hrf⟩ := G.exists_leader_reflTransGen f.1
  have step : ∀ {z : V}, Relation.ReflTransGen G.HasEdge r z → ∀ (hz : z ∈ G.followerSet),
      ∃ (l : G.leaderSet) (u : G.followerSet),
        G.HasEdge l.1 u.1 ∧
          Relation.ReflTransGen (G.induce G.followerSet).HasEdge u ⟨z, hz⟩ := by
    intro z hrz
    induction hrz with
    | refl => exact fun hz ↦ absurd hr hz
    | @tail b c _ hbc ih =>
      intro hc
      by_cases hb : G.IsLeader b
      · exact ⟨⟨b, hb⟩, ⟨c, hc⟩, hbc, Relation.ReflTransGen.refl⟩
      · obtain ⟨l, u, hlu, hub⟩ := ih hb
        exact ⟨l, u, hlu, hub.tail hbc⟩
  exact step hrf f.2

/-- **Global zero-spectral projector on arbitrary finite topologies**: every finite signed digraph
`G` admits a zero-spectral projector `P` of `G.laplacian`. If every node of `G` is structurally
unbalanced, `P = 0` (so `-G.laplacian` is Hurwitz stable). -/
theorem exists_isZeroSpectralProjector {V : Type*} [Fintype V] [DecidableEq V]
    (G : SignedDigraph V) :
    ∃ P : Matrix V V ℝ, IsZeroSpectralProjector G.laplacian P ∧
      ((∀ i : V, G.IsStructurallyUnbalancedNode i) → P = 0) := by
  classical
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · exact ⟨0, isZeroSpectralProjector_of_isEmpty G.laplacian, fun _ ↦ rfl⟩
  · let eComp : (Σ q : LeaderComp G, G.compSet q) ≃ G.leaderSet :=
      { toFun := fun ⟨_, u⟩ ↦ ⟨u.1, u.2.1⟩
        invFun := fun l ↦ ⟨Quotient.mk (leaderSetoid G) l, ⟨l.1, l.2, rfl⟩⟩
        left_inv := fun ⟨q, ⟨u, hu, hq⟩⟩ ↦ by subst hq; rfl
        right_inv := fun _ ↦ rfl }
    let eLF : G.leaderSet ⊕ G.followerSet ≃ V :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun v ↦ if hv : G.IsLeader v then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, hv⟩
        left_inv := by
          rintro (l | f)
          · have hl : G.IsLeader l.1 := l.2
            simp [hl]
          · have hf : ¬ G.IsLeader f.1 := f.2
            simp [hf]
        right_inv := fun v ↦ by by_cases hv : G.IsLeader v <;> simp [hv] }
    let eV : (Σ q : LeaderComp G, G.compSet q) ⊕ G.followerSet ≃ V :=
      (Equiv.sumCongr eComp (Equiv.refl G.followerSet)).trans eLF
    have heV_inl : ∀ (q : LeaderComp G) (u : G.compSet q), eV (Sum.inl ⟨q, u⟩) = u.1 :=
      fun _ _ ↦ rfl
    have heV_inr : ∀ (f : G.followerSet), eV (Sum.inr f) = f.1 := fun _ ↦ rfl
    let Lq : ∀ q : LeaderComp G, Matrix (G.compSet q) (G.compSet q) ℝ :=
      fun q ↦ (G.induce (G.compSet q)).laplacian
    let L₁ : Matrix (Σ q : LeaderComp G, G.compSet q) (Σ q : LeaderComp G, G.compSet q) ℝ :=
      Matrix.blockDiagonal' Lq
    let C : Matrix G.followerSet (Σ q : LeaderComp G, G.compSet q) ℝ :=
      Matrix.of fun f l ↦ G.adjWeight f.1 l.2.1
    let dF : G.followerSet → ℝ := fun f ↦ ∑ l : G.leaderSet, |G.adjWeight f.1 l.1|
    let M₂ : Matrix G.followerSet G.followerSet ℝ :=
      (G.induce G.followerSet).laplacian + Matrix.diagonal dF
    have hLsub : G.laplacian.submatrix eV eV = Matrix.fromBlocks L₁ 0 (-C) M₂ := by
      ext x y
      rcases x with ⟨q₁, u⟩ | f₁ <;> rcases y with ⟨q₂, v⟩ | f₂
      · simp only [Matrix.submatrix_apply, heV_inl, Matrix.fromBlocks_apply₁₁, L₁,
          Matrix.blockDiagonal'_apply]
        by_cases hq : q₁ = q₂
        · subst hq
          simp only [↓reduceDIte, cast_eq, Lq]
          by_cases huv : u = v
          · subst huv
            rw [G.laplacian_diag, (G.induce (G.compSet q₁)).laplacian_diag u]
            exact (sum_subtype_eq_univ_of_eq_zero (fun k ↦ |G.adjWeight u.1 k|) fun k hk ↦ by
              have hne : ¬ G.HasEdge k u.1 := compSet_hasNoExternalInEdges G q₁ k hk u.1 u.2
              rw [hasEdge_iff, not_not] at hne
              simp [hne]).symm
          · have huv' : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
            rw [G.laplacian_offDiag huv', (G.induce (G.compSet q₁)).laplacian_offDiag huv,
              induce_adjWeight]
        · simp only [hq, ↓reduceDIte]
          have hv_not : v.1 ∉ G.compSet q₁ := fun hv ↦ by
            obtain ⟨huL, hqu⟩ := u.2
            obtain ⟨hvL, hqv⟩ := hv
            obtain ⟨hvL', hqv'⟩ := v.2
            exact hq (hqv.symm.trans hqv')
          have hne : u.1 ≠ v.1 := fun heq ↦ hv_not (heq ▸ u.2)
          have hzero : ¬ G.HasEdge v.1 u.1 :=
            compSet_hasNoExternalInEdges G q₁ v.1 hv_not u.1 u.2
          rw [hasEdge_iff, not_not] at hzero
          rw [G.laplacian_offDiag hne, hzero, neg_zero]
      · simp only [Matrix.submatrix_apply, heV_inl, heV_inr, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply]
        have huL : u.1 ∈ G.leaderSet := u.2.1
        have hfL : f₂.1 ∉ G.leaderSet := f₂.2
        have hne : u.1 ≠ f₂.1 := fun heq ↦ hfL (heq ▸ huL)
        have hzero : ¬ G.HasEdge f₂.1 u.1 := hasNoExternalInEdges_leaderSet G f₂.1 hfL u.1 huL
        rw [hasEdge_iff, not_not] at hzero
        rw [G.laplacian_offDiag hne, hzero, neg_zero]
      · simp only [Matrix.submatrix_apply, heV_inr, heV_inl, Matrix.fromBlocks_apply₂₁,
          Matrix.neg_apply, Matrix.of_apply, C]
        have hvL : v.1 ∈ G.leaderSet := v.2.1
        have hfL : f₁.1 ∉ G.leaderSet := f₁.2
        have hne : f₁.1 ≠ v.1 := fun heq ↦ hfL (heq.symm ▸ hvL)
        rw [G.laplacian_offDiag hne]
      · simp only [Matrix.submatrix_apply, heV_inr, Matrix.fromBlocks_apply₂₂,
          Matrix.add_apply, M₂]
        by_cases hff : f₁ = f₂
        · subst hff
          rw [G.laplacian_diag, (G.induce G.followerSet).laplacian_diag f₁,
            Matrix.diagonal_apply_eq]
          change ∑ k : V, |G.adjWeight f₁.1 k| =
            (∑ k : G.followerSet, |G.adjWeight f₁.1 k.1|) +
              ∑ l : G.leaderSet, |G.adjWeight f₁.1 l.1|
          rw [← Equiv.sum_comp eLF, Fintype.sum_sum_type, add_comm]
          rfl
        · have hff' : f₁.1 ≠ f₂.1 := Subtype.coe_ne_coe.mpr hff
          rw [G.laplacian_offDiag hff', (G.induce G.followerSet).laplacian_offDiag hff,
            Matrix.diagonal_apply_ne _ hff, add_zero]
          rfl
    have hM₂ : (-M₂).IsHurwitzStable := by
      refine ((G.induce G.followerSet).isHurwitzStable_neg_laplacian_add_diagonal
        (fun f ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun f ↦ ?_).1
      obtain ⟨l, u, hlu, huf⟩ := exists_edge_from_leader_and_reflTransGen_follower f
      refine ⟨u, ?_, huf⟩
      exact Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨l, Finset.mem_univ l, abs_pos.mpr hlu⟩
    have hPq_ex : ∀ q : LeaderComp G,
        ∃ Pq : Matrix (G.compSet q) (G.compSet q) ℝ,
          IsZeroSpectralProjector (Lq q) Pq ∧
            ((G.induce (G.compSet q)).IsStructurallyUnbalanced → Pq = 0) := by
      intro q
      have hSCq : (G.induce (G.compSet q)).IsStronglyConnected := compSet_isStronglyConnected G q
      by_cases hbal : (G.induce (G.compSet q)).IsStructurallyBalanced
      · obtain ⟨σ, hσ, hsign⟩ :=
          (G.induce (G.compSet q)).isStructurallyBalanced_iff_exists_signVector.mp hbal
        have : Nonempty (G.compSet q) := ⟨⟨(Quotient.out q).1,
          (compSet_eq_closedAncestorNodes G q).symm ▸
            G.self_mem_closedAncestorNodes (Quotient.out q).1⟩⟩
        let η := IsStronglyConnected.leftZeroVec (G.induce (G.compSet q)) σ
        obtain ⟨hηL, hdot, _⟩ := hSCq.leftZeroVec_spec hσ hsign
        have hLσ : Lq q *ᵥ σ = 0 := laplacian_mulVec_signVector_eq_zero hσ hsign
        have hPq : IsZeroSpectralProjector (Lq q) (rankOneSpectralProjector σ η) :=
          isZeroSpectralProjector_rankOne_of_real_ker hLσ hηL hdot.ne'
            (fun z hz hzne ↦ IsStronglyConnected.re_pos_of_aeval_charpoly_eq_zero hz hzne)
            (fun v hv ↦ (hSCq.laplacian_mulVec_eq_zero_iff hσ hsign v).mp hv)
        exact ⟨rankOneSpectralProjector σ η, hPq, fun hunbal ↦ absurd hbal hunbal⟩
      · have hunbal : (G.induce (G.compSet q)).IsStructurallyUnbalanced := hbal
        exact ⟨0, isZeroSpectralProjector_zero_of_isHurwitzStable
          (hSCq.isHurwitzStable_neg_laplacian_of_unbalanced hunbal).1, fun _ ↦ rfl⟩
    choose Pq hPq_spec hPq_unbal using hPq_ex
    let P₁ : Matrix (Σ q : LeaderComp G, G.compSet q) (Σ q : LeaderComp G, G.compSet q) ℝ :=
      Matrix.blockDiagonal' Pq
    have hP₁ : IsZeroSpectralProjector L₁ P₁ :=
      isZeroSpectralProjector_blockDiag_sigma Lq Pq hPq_spec
    let Pblk : Matrix ((Σ q : LeaderComp G, G.compSet q) ⊕ G.followerSet)
        ((Σ q : LeaderComp G, G.compSet q) ⊕ G.followerSet) ℝ :=
      Matrix.fromBlocks P₁ 0 (M₂⁻¹ * C * P₁) 0
    have hPblk : IsZeroSpectralProjector (Matrix.fromBlocks L₁ 0 (-C) M₂) Pblk :=
      hP₁.fromBlocks_lower hM₂
    let P : Matrix V V ℝ := Pblk.submatrix eV.symm eV.symm
    have hPsub : P.submatrix eV eV = Pblk := by ext x y; simp [P]
    have hP : IsZeroSpectralProjector G.laplacian P := by
      rw [← isZeroSpectralProjector_submatrix_equiv eV, hLsub, hPsub]
      exact hPblk
    refine ⟨P, hP, fun hall_unbal ↦ ?_⟩
    have hPq0 : ∀ q : LeaderComp G, Pq q = 0 :=
      fun q ↦ hPq_unbal q (compSet_isStructurallyUnbalanced_of_forall hall_unbal q)
    have hP₁0 : P₁ = 0 := by
      ext ⟨q₁, u⟩ ⟨q₂, v⟩
      simp only [P₁, Matrix.blockDiagonal'_apply, Matrix.zero_apply]
      split_ifs with hq
      · subst hq; simp [hPq0 q₁]
      · rfl
    have hPblk0 : Pblk = 0 := by
      simp [Pblk, hP₁0, ← Matrix.fromBlocks_zero]
    ext i j
    simp [P, hPblk0]

/-- **Theorem 5 (Part 1, unconditional bipartite containment tracking)**: every finite signed
digraph under arbitrary topology satisfies `G.ReachesBipartiteContainmentTracking`. -/
theorem theorem5_reachesBipartiteContainmentTracking {V : Type*} [Fintype V] [DecidableEq V]
    (G : SignedDigraph V) : G.ReachesBipartiteContainmentTracking := by
  classical
  obtain ⟨P, hP, _⟩ := exists_isZeroSpectralProjector G
  intro x₀
  set θ : V → ℝ := P *ᵥ x₀
  refine ⟨θ, G.tendsto_trajectory_of_isZeroSpectralProjector hP x₀, fun i ↦ ?_⟩
  have : Nonempty V := ⟨i⟩
  have hLθ : G.laplacian *ᵥ θ = 0 := hP.mul_mulVec_eq_zero x₀
  let Lfin : Finset V := G.leaderSet.toFinset
  have hLfin_ne : Lfin.Nonempty := by
    obtain ⟨l, hl⟩ := G.leaderSet_nonempty
    exact ⟨l, Set.mem_toFinset.mpr hl⟩
  obtain ⟨jmax, hjmax_mem, hjmax_max⟩ :=
    Finset.exists_max_image Lfin (fun j ↦ |θ j|) hLfin_ne
  refine ⟨jmax, Set.mem_toFinset.mp hjmax_mem, ?_⟩
  rw [Set.mem_Icc, ← abs_le]
  by_contra! hgt
  obtain ⟨i₀, -, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun k ↦ |θ k|) Finset.univ_nonempty
  have hle_all : ∀ k : V, |θ k| ≤ |θ i₀| := fun k ↦ hi₀_max k (Finset.mem_univ k)
  obtain ⟨l, hl, hli₀⟩ := G.exists_leader_reflTransGen i₀
  have habs_l : |θ l| = |θ i₀| :=
    maxModulus_backward_reflTransGen hLθ hle_all hli₀ rfl
  have hlt_l : |θ l| ≤ |θ jmax| := hjmax_max l (Set.mem_toFinset.mpr hl)
  have hjmax_lt : |θ jmax| < |θ i₀| := lt_of_lt_of_le hgt (hle_all i)
  linarith

/-- **Theorem 5 (Part 2, verbatim equivalence)**: for an arbitrary finite signed digraph `G`,
`G.ReachesStateStability ↔ ∀ i : V, G.IsStructurallyUnbalancedNode i`. -/
theorem theorem5_part2 {V : Type*} [Fintype V] [DecidableEq V] (G : SignedDigraph V) :
    G.ReachesStateStability ↔ ∀ i : V, G.IsStructurallyUnbalancedNode i := by
  classical
  constructor
  · intro hstab i
    rw [isStructurallyUnbalancedNode_iff]
    intro hbal
    let S := G.closedAncestorNodes i
    have hNoExt : G.HasNoExternalInEdges S := G.hasNoExternalInEdges_closedAncestorNodes i
    obtain ⟨σ, hσ, hsign⟩ :=
      (G.ancestorSubgraph i).isStructurallyBalanced_iff_exists_signVector.mp hbal
    have hLσ : (G.ancestorSubgraph i).laplacian *ᵥ σ = 0 :=
      laplacian_mulVec_signVector_eq_zero hσ hsign
    let x₀ : V → ℝ := fun u ↦ if hu : u ∈ S then σ ⟨u, hu⟩ else 0
    let y : ℝ → S → ℝ := fun t u ↦ G.trajectory x₀ t u.1
    have hy : (G.ancestorSubgraph i).IsSystemTrajectory σ y := by
      rw [isSystemTrajectory_iff_laplacian]
      refine ⟨by ext u; simp [y, x₀, u.2], fun t ↦ ?_⟩
      rw [hasDerivAt_pi]
      intro u
      have hcoord := hasDerivAt_pi.mp (G.hasDerivAt_trajectory x₀ t) u.1
      refine hcoord.congr_deriv ?_
      change -((G.laplacian *ᵥ G.trajectory x₀ t) u.1) =
        -((G.ancestorSubgraph i).laplacian *ᵥ y t) u
      rw [← induce_laplacian_mulVec_of_hasNoExternalInEdges hNoExt (G.trajectory x₀ t) u]
      rfl
    have hy_eq : ∀ t : ℝ, y t = σ := by
      intro t
      rw [hy.eq_trajectory]
      exact trajectory_eq_const_of_laplacian_mulVec_eq_zero hLσ t
    have htraj_i : ∀ t : ℝ, G.trajectory x₀ t i = σ ⟨i, G.self_mem_closedAncestorNodes i⟩ :=
      fun t ↦ congrFun (hy_eq t) ⟨i, G.self_mem_closedAncestorNodes i⟩
    have hlim_i : Tendsto (fun t : ℝ ↦ G.trajectory x₀ t i) atTop (𝓝 0) :=
      (continuous_apply i).continuousAt.tendsto.comp (hstab x₀)
    have hconst_i : Tendsto (fun t : ℝ ↦ G.trajectory x₀ t i) atTop
        (𝓝 (σ ⟨i, G.self_mem_closedAncestorNodes i⟩)) := by
      simpa only [htraj_i] using tendsto_const_nhds
    have h0 : σ ⟨i, G.self_mem_closedAncestorNodes i⟩ = 0 :=
      tendsto_nhds_unique hconst_i hlim_i
    exact hσ.ne_zero ⟨i, G.self_mem_closedAncestorNodes i⟩ h0
  · intro hall_unbal
    obtain ⟨P, hP, hP0⟩ := exists_isZeroSpectralProjector G
    rw [hP0 hall_unbal, isZeroSpectralProjector_zero_iff] at hP
    exact reachesStateStability_of_isHurwitzStable_neg_laplacian hP

/-- **Theorem 5 (Part 1, sharp repaired equivalence excluding state stability)**: for an arbitrary
finite signed digraph `G`, `(G.ReachesBipartiteContainmentTracking ∧ ¬ G.ReachesStateStability)`
holds if and only if `G` has at least one structurally balanced node. -/
theorem theorem5_part1_sharp {V : Type*} [Fintype V] [DecidableEq V] (G : SignedDigraph V) :
    (G.ReachesBipartiteContainmentTracking ∧ ¬ G.ReachesStateStability) ↔
      ∃ i : V, G.IsStructurallyBalancedNode i := by
  rw [theorem5_part2]
  push Not
  simp only [isStructurallyUnbalancedNode_iff, not_not,
    theorem5_reachesBipartiteContainmentTracking G, true_and]

end ArbitraryTopology

end SignedDigraph

end Papers.arxiv_2105_02402

module

/- Source paper attribution (adapted work):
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

public import Papers.arxiv_2103_03432.ChannelLaplacian
public import Papers.arxiv_2103_03432.PrivacyDegree
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Synchronization Update Law, Trajectory Privacy, and Stacked Permutation Matrix

This module formalizes the distributed synchronization update law of Section IV.C, its exact
privacy degree along trajectories, and the channel-to-agent permutation operator of Section V.B from
Silun Zhang, Thomas Ohlson Timoudas, and Munther Dahleh,
*"Network Consensus with Privacy: A Secret Sharing Method"* (`arXiv:2103.03432v1`), proved under
standard Lean axioms.

## Main declarations

* `intermediateEncodedStep`, `syncUpdatedStateCoeff`, `syncUpdatedState`, `syncUpdatedCoeff`,
  `syncUpdatedEncoded`: single-step distributed consensus and Vandermonde least-squares projection
  operators.
* `intermediateEncodedStep_congr_assigned`, `intermediateEncodedStep_eq_channelLapMatrix`,
  `syncUpdatedEncoded_eq_projEncodedMatrix`: single-channel neighbor-access property and stacked
  channel-wise and agent-wise update identities.
* `syncStateCoeffRun`, `syncState`, `syncCoeff`, `syncEncoded`, `syncEdgeEncoding`,
  `reconstructState_syncEncoded`, `hasExactPrivacyDegree_syncEdgeEncoding`,
  `reconstructNeighborState_syncEdgeEncoding`, `syncEdgeEncoding_congr_dflt`,
  `hasPrivacyDegree_syncEdgeEncoding_iff_dflt`,
  `hasExactPrivacyDegree_syncEdgeEncoding_iff_dflt`, `syncEdgeEncodingVec`,
  `hasPrivacyDegreeVec_syncEdgeEncodingVec`, `hasExactPrivacyDegreeVec_syncEdgeEncodingVec`:
  full discrete-time trajectories, prefix locality, Lagrange state recovery at every time step and
  from neighbor subsets, default-channel invariance, and scalar and $\mathbb{R}^d$ exact privacy
  degree under proper channel assignments.
* `stackedEncoded`, `stackedEncodedFlat`, `stackedEncodedAgent`, `stackedEncodedAgentFlat`,
  `permMapFormula`, `permEquiv`, `permMatrixGFlat`: channel-major and agent-major stacked vectors,
  the explicit floor/ceiling permutation mapping, and its orthogonal permutation matrix.
* `permMapFormula_example_two_three`, `permMatrixGFlat_mulVec_example_two_three`: concrete
  verification of the $N = 2$, $M = 3$ permutation example.

## Source correspondence

* Equations (9a)–(9c) (`\label{eq:update_law_total}`, `\label{eq:update_law_a}`,
  `\label{eq:update_law_b}`, `\label{eq:update_law_c}`, lines 761–771 of
  `privacy.tex`): `intermediateEncodedStep`,
  `syncUpdatedStateCoeff`, `syncUpdatedState`, `syncUpdatedCoeff`, `syncUpdatedEncoded`,
  `syncStateCoeffRun`, `syncState`, `syncCoeff`, `syncEncoded`.
* Remark 3 on single-channel neighbor access (lines 799–801):
  `intermediateEncodedStep_congr_assigned`.
* Lemma 5 along trajectories (`\label{lem:recon_unrecon_poly}`, lines 828–835) and Remark 7
  (`\label{rem:high_dim}`, lines 539, 1356–1358): `reconstructState_syncEncoded`,
  `hasExactPrivacyDegree_syncEdgeEncoding`, `reconstructNeighborState_syncEdgeEncoding`,
  `syncEdgeEncoding_congr_dflt`, `hasPrivacyDegree_syncEdgeEncoding_iff_dflt`,
  `hasExactPrivacyDegree_syncEdgeEncoding_iff_dflt`, `syncEdgeEncodingVec`,
  `hasPrivacyDegreeVec_syncEdgeEncodingVec`, `hasExactPrivacyDegreeVec_syncEdgeEncodingVec`.
* Equations (14a)–(14b) (`\label{eq:stack_update_ki_total}`, lines 908–913):
  `intermediateEncodedStep_eq_channelLapMatrix`, `syncUpdatedEncoded_eq_projEncodedMatrix`.
* Equation (25) (`\label{eq:permutation_map}`, lines 1138–1152) and Example 10 ($N = 2$, $M = 3$,
  lines 1153–1192): `permMapFormula`, `permEquiv`, `permEquiv_coe_add_one_eq_permMapFormula`,
  `permMatrixGFlat`, `permMatrixGFlat_mulVec_stackedEncodedFlat`,
  `permMapFormula_example_two_three`, `permMatrixGFlat_mulVec_example_two_three`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_03432

open Finset Matrix SimpleGraph
open scoped BigOperators Kronecker

/-! ### 1. Section IV.C: Single-Step Synchronization Update Law -/

section SyncStep

variable {N M : ℕ}

/-- Channel-wise intermediate consensus update
$\widetilde{r}_i^k = r_i^k + \gamma \sum_{j \in \mathcal{N}_i} l_{ij}^k (r_j^k - r_i^k)$
for agent $i$ on channel $k$. -/
def intermediateEncodedStep (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (γ : ℝ)
    (c : G.EdgeLabeling (Fin M)) (r : Fin N → Fin M → ℝ) (i : Fin N) (k : Fin M) : ℝ :=
  r i k + γ * ∑ j ∈ G.neighborFinset i, channelEdgeWeight G c k i j * (r j k - r i k)

theorem intermediateEncodedStep_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (γ : ℝ)
    (c : G.EdgeLabeling (Fin M)) (r : Fin N → Fin M → ℝ) :
    intermediateEncodedStep G γ c r = fun i k ↦
      r i k + γ * ∑ j ∈ G.neighborFinset i, channelEdgeWeight G c k i j * (r j k - r i k) := by
  rfl

@[simp, grind =]
theorem intermediateEncodedStep_apply (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (γ : ℝ)
    (c : G.EdgeLabeling (Fin M)) (r : Fin N → Fin M → ℝ) (i : Fin N) (k : Fin M) :
    intermediateEncodedStep G γ c r i k =
      r i k + γ * ∑ j ∈ G.neighborFinset i, channelEdgeWeight G c k i j * (r j k - r i k) := by
  rfl

/-- Single-channel neighbor access: for fixed agent $i$, `intermediateEncodedStep G γ c r i`
depends on each neighbor $j \in \mathcal{N}_i$ exclusively through the single encoded share
$r_j^{c_{ij}}$ on the channel assigned to edge $(i, j)$. -/
theorem intermediateEncodedStep_congr_assigned (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (γ : ℝ) (c : G.EdgeLabeling (Fin M)) {r₁ r₂ : Fin N → Fin M → ℝ} (i : Fin N)
    (hi : r₁ i = r₂ i)
    (hnb : ∀ (j : Fin N) (h : G.Adj i j), r₁ j (c ⟨s(i, j), h⟩) = r₂ j (c ⟨s(i, j), h⟩)) :
    intermediateEncodedStep G γ c r₁ i = intermediateEncodedStep G γ c r₂ i := by
  ext k
  simp only [intermediateEncodedStep_apply, hi]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hadj : G.Adj i j := (G.mem_neighborFinset i j).mp hj
  rw [channelEdgeWeight_of_adj G c k hadj]
  split_ifs with hck
  · subst hck
    exact congrArg (1 * ·) (congrArg (· - r₂ i _) (hnb j hadj))
  · ring

/-- Stacked channel-wise matrix form of the intermediate consensus update:
$\widetilde{r}^k = (I_N - \gamma L^k) r^k$. -/
theorem intermediateEncodedStep_eq_channelLapMatrix (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (γ : ℝ) (c : G.EdgeLabeling (Fin M)) (r : Fin N → Fin M → ℝ) (k : Fin M) (i : Fin N) :
    intermediateEncodedStep G γ c r i k =
      ((1 - γ • channelLapMatrix G c k) *ᵥ fun j ↦ r j k) i := by
  rw [intermediateEncodedStep_apply, sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  have hlap : (∑ j : Fin N, channelLapMatrix G c k i j * r j k) =
      ∑ j ∈ G.neighborFinset i, channelEdgeWeight G c k i j * (r i k - r j k) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : channelLapMatrix G c k i i * r i k =
        ∑ j ∈ G.neighborFinset i, channelEdgeWeight G c k i j * r i k := by
      rw [channelLapMatrix_diag, Finset.sum_mul]
    have hoff : (∑ j ∈ Finset.univ.erase i, channelLapMatrix G c k i j * r j k) =
        -∑ j ∈ G.neighborFinset i, channelEdgeWeight G c k i j * r j k := by
      have herase : (∑ j ∈ Finset.univ.erase i, channelLapMatrix G c k i j * r j k) =
          -∑ j ∈ Finset.univ.erase i, channelEdgeWeight G c k i j * r j k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        rw [channelLapMatrix_offDiag G c k hji, neg_mul]
      rw [herase]
      congr 1
      symm
      refine Finset.sum_subset (fun j hj ↦ Finset.mem_erase.mpr
          ⟨(G.ne_of_adj ((G.mem_neighborFinset i j).mp hj)).symm, Finset.mem_univ j⟩) ?_
      intro j _ hnot
      have hna : ¬ G.Adj i j := fun ha ↦ hnot ((G.mem_neighborFinset i j).mpr ha)
      rw [channelEdgeWeight_of_not_adj G c k hna, zero_mul]
    rw [hdiag, hoff, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlap]
  have hneg : (∑ j ∈ G.neighborFinset i, channelEdgeWeight G c k i j * (r j k - r i k)) =
      -∑ j ∈ G.neighborFinset i, channelEdgeWeight G c k i j * (r i k - r j k) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hneg]
  ring

/-- Least-squares projected state-and-coefficient vector
$T_i \widetilde{r}_i \in \mathbb{R}^{p_i+1}$ for agent $i$. -/
noncomputable def syncUpdatedStateCoeff (s : Fin M → ℝ) (p : Fin N → ℕ)
    (rTilde : Fin N → Fin M → ℝ) (i : Fin N) : Fin (p i + 1) → ℝ :=
  (projCoeffMatrix s (p i)).mulVec (rTilde i)

theorem syncUpdatedStateCoeff_def (s : Fin M → ℝ) (p : Fin N → ℕ)
    (rTilde : Fin N → Fin M → ℝ) (i : Fin N) :
    syncUpdatedStateCoeff s p rTilde i = (projCoeffMatrix s (p i)).mulVec (rTilde i) := by
  rfl

@[simp, grind =]
theorem syncUpdatedStateCoeff_apply (s : Fin M → ℝ) (p : Fin N → ℕ)
    (rTilde : Fin N → Fin M → ℝ) (i : Fin N) (ℓ : Fin (p i + 1)) :
    syncUpdatedStateCoeff s p rTilde i ℓ = (projCoeffMatrix s (p i)).mulVec (rTilde i) ℓ := by
  rfl

/-- Updated scalar local state $x_i(t+1) = (T_i \widetilde{r}_i(t+1))_0$ for agent $i$. -/
noncomputable def syncUpdatedState (s : Fin M → ℝ) (p : Fin N → ℕ)
    (rTilde : Fin N → Fin M → ℝ) (i : Fin N) : ℝ :=
  syncUpdatedStateCoeff s p rTilde i 0

theorem syncUpdatedState_def (s : Fin M → ℝ) (p : Fin N → ℕ) (rTilde : Fin N → Fin M → ℝ) :
    syncUpdatedState s p rTilde = fun i ↦ syncUpdatedStateCoeff s p rTilde i 0 := by
  rfl

@[simp, grind =]
theorem syncUpdatedState_apply (s : Fin M → ℝ) (p : Fin N → ℕ)
    (rTilde : Fin N → Fin M → ℝ) (i : Fin N) :
    syncUpdatedState s p rTilde i = (projCoeffMatrix s (p i)).mulVec (rTilde i) 0 := by
  rfl

/-- Updated private polynomial coefficient vector $a_i(t+1) \in \mathbb{R}^{p_i}$ for agent $i$. -/
noncomputable def syncUpdatedCoeff (s : Fin M → ℝ) (p : Fin N → ℕ)
    (rTilde : Fin N → Fin M → ℝ) (i : Fin N) : Fin (p i) → ℝ :=
  Fin.tail (syncUpdatedStateCoeff s p rTilde i)

theorem syncUpdatedCoeff_def (s : Fin M → ℝ) (p : Fin N → ℕ) (rTilde : Fin N → Fin M → ℝ) :
    syncUpdatedCoeff s p rTilde = fun i ↦ Fin.tail (syncUpdatedStateCoeff s p rTilde i) := by
  rfl

@[simp, grind =]
theorem syncUpdatedCoeff_apply (s : Fin M → ℝ) (p : Fin N → ℕ)
    (rTilde : Fin N → Fin M → ℝ) (i : Fin N) (ℓ : Fin (p i)) :
    syncUpdatedCoeff s p rTilde i ℓ = (projCoeffMatrix s (p i)).mulVec (rTilde i) ℓ.succ := by
  rfl

/-- Re-encoded share vector $r_i(t+1) = (f_i(s_1, t+1), \dots, f_i(s_M, t+1)) \in \mathbb{R}^M$
for agent $i$. -/
noncomputable def syncUpdatedEncoded (s : Fin M → ℝ) (p : Fin N → ℕ)
    (rTilde : Fin N → Fin M → ℝ) (i : Fin N) : Fin M → ℝ :=
  encodeState s (syncUpdatedState s p rTilde i) (syncUpdatedCoeff s p rTilde i)

theorem syncUpdatedEncoded_def (s : Fin M → ℝ) (p : Fin N → ℕ) (rTilde : Fin N → Fin M → ℝ) :
    syncUpdatedEncoded s p rTilde = fun i ↦
      encodeState s (syncUpdatedState s p rTilde i) (syncUpdatedCoeff s p rTilde i) := by
  rfl

/-- Agent-wise subspace projection form of the re-encoding step:
$r_i(t+1) = \overline{T}_i \widetilde{r}_i(t+1)$. -/
@[simp, grind =]
theorem syncUpdatedEncoded_eq_projEncodedMatrix (s : Fin M → ℝ) (p : Fin N → ℕ)
    (rTilde : Fin N → Fin M → ℝ) (i : Fin N) :
    syncUpdatedEncoded s p rTilde i = (projEncodedMatrix s (p i)).mulVec (rTilde i) := by
  rw [syncUpdatedEncoded_def]
  dsimp only
  rw [← vandermondeRect_mulVec_cons]
  have hcons : Fin.cons (syncUpdatedState s p rTilde i) (syncUpdatedCoeff s p rTilde i) =
      (projCoeffMatrix s (p i)).mulVec (rTilde i) :=
    Fin.cons_self_tail _
  rw [hcons, projEncodedMatrix_def, mulVec_mulVec]

end SyncStep

/-! ### 2. Full Discrete-Time Synchronization Trajectories and Trajectory Privacy -/

section SyncTrajectory

variable {N M : ℕ}

/-- Recursive discrete-time evolution of the stacked state-and-coefficient vectors
$(x_i(t), a_i(t)) \in \mathbb{R}^{p_i + 1}$ under the synchronization update law. -/
noncomputable def syncStateCoeffRun (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M)) :
    ℕ → ∀ i : Fin N, Fin (p i + 1) → ℝ
  | 0 => fun i ↦ Fin.cons (x₀ i) (a₀ i)
  | t + 1 =>
      let cur := syncStateCoeffRun G s γ p x₀ a₀ c t
      let r := fun i ↦ encodeState s (cur i 0) (Fin.tail (cur i))
      syncUpdatedStateCoeff s p (intermediateEncodedStep G γ (c t) r)

theorem syncStateCoeffRun_zero (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M)) (i : Fin N) :
    syncStateCoeffRun G s γ p x₀ a₀ c 0 i = Fin.cons (x₀ i) (a₀ i) := by
  rfl

/-- Local scalar state trajectory $x_i(t)$ of agent $i$ at time $t \in \mathbb{N}$. -/
noncomputable def syncState (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M))
    (t : ℕ) (i : Fin N) : ℝ :=
  syncStateCoeffRun G s γ p x₀ a₀ c t i 0

theorem syncState_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) (i : Fin N) :
    syncState G s γ p x₀ a₀ c t i = syncStateCoeffRun G s γ p x₀ a₀ c t i 0 := by
  rfl

/-- Private polynomial coefficient trajectory $a_i(t) \in \mathbb{R}^{p_i}$ of agent $i$ at time
$t \in \mathbb{N}$. -/
noncomputable def syncCoeff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M))
    (t : ℕ) (i : Fin N) : Fin (p i) → ℝ :=
  Fin.tail (syncStateCoeffRun G s γ p x₀ a₀ c t i)

theorem syncCoeff_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) (i : Fin N) :
    syncCoeff G s γ p x₀ a₀ c t i = Fin.tail (syncStateCoeffRun G s γ p x₀ a₀ c t i) := by
  rfl

/-- Encoded share vector trajectory $r_i(t) \in \mathbb{R}^M$ of agent $i$ at time
$t \in \mathbb{N}$. -/
noncomputable def syncEncoded (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M))
    (t : ℕ) (i : Fin N) : Fin M → ℝ :=
  encodeState s (syncState G s γ p x₀ a₀ c t i) (syncCoeff G s γ p x₀ a₀ c t i)

theorem syncEncoded_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) (i : Fin N) :
    syncEncoded G s γ p x₀ a₀ c t i =
      encodeState s (syncState G s γ p x₀ a₀ c t i) (syncCoeff G s γ p x₀ a₀ c t i) := by
  rfl

@[simp, grind =]
theorem syncState_zero (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M)) (i : Fin N) :
    syncState G s γ p x₀ a₀ c 0 i = x₀ i := by
  rfl

@[simp, grind =]
theorem syncCoeff_zero (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M)) (i : Fin N) :
    syncCoeff G s γ p x₀ a₀ c 0 i = a₀ i := by
  ext ℓ
  rfl

@[simp, grind =]
theorem syncEncoded_zero (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M)) (i : Fin N) :
    syncEncoded G s γ p x₀ a₀ c 0 i = encodeState s (x₀ i) (a₀ i) := by
  rw [syncEncoded_def, syncState_zero, syncCoeff_zero]

theorem syncStateCoeffRun_succ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) :
    syncStateCoeffRun G s γ p x₀ a₀ c (t + 1) =
      syncUpdatedStateCoeff s p
        (intermediateEncodedStep G γ (c t) (syncEncoded G s γ p x₀ a₀ c t)) := by
  rfl

theorem syncState_succ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) (i : Fin N) :
    syncState G s γ p x₀ a₀ c (t + 1) i =
      syncUpdatedState s p
        (intermediateEncodedStep G γ (c t) (syncEncoded G s γ p x₀ a₀ c t)) i := by
  rfl

theorem syncCoeff_succ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) (i : Fin N) :
    syncCoeff G s γ p x₀ a₀ c (t + 1) i =
      syncUpdatedCoeff s p
        (intermediateEncodedStep G γ (c t) (syncEncoded G s γ p x₀ a₀ c t)) i := by
  rfl

/-- Agent-wise projected recurrence for the encoded state vector:
$r_i(t+1) = \overline{T}_i \widetilde{r}_i(t+1)$. -/
theorem syncEncoded_succ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) (i : Fin N) :
    syncEncoded G s γ p x₀ a₀ c (t + 1) i =
      (projEncodedMatrix s (p i)).mulVec
        (intermediateEncodedStep G γ (c t) (syncEncoded G s γ p x₀ a₀ c t) i) := by
  rw [syncEncoded_def, syncState_succ, syncCoeff_succ, ← syncUpdatedEncoded_eq_projEncodedMatrix,
    syncUpdatedEncoded_def]

/-- Prefix causality: the state-and-coefficient vector at time $t$ depends only on the channel
selections $c(0), \dots, c(t - 1)$. -/
theorem syncStateCoeffRun_congr_lt (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) {c₁ c₂ : ℕ → G.EdgeLabeling (Fin M)} {t : ℕ}
    (hc : ∀ τ < t, c₁ τ = c₂ τ) :
    syncStateCoeffRun G s γ p x₀ a₀ c₁ t = syncStateCoeffRun G s γ p x₀ a₀ c₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [syncStateCoeffRun_succ, syncStateCoeffRun_succ]
      have henc : syncEncoded G s γ p x₀ a₀ c₁ t = syncEncoded G s γ p x₀ a₀ c₂ t := by
        ext i k
        rw [syncEncoded_def, syncEncoded_def, syncState_def, syncState_def,
          syncCoeff_def, syncCoeff_def, ih (fun τ hτ ↦ hc τ (Nat.lt_succ_of_lt hτ))]
      rw [henc, hc t (Nat.lt_succ_self t)]

/-- Prefix causality for `syncEncoded`: $r(t)$ depends only on $c(0), \dots, c(t - 1)$. -/
theorem syncEncoded_congr_lt (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) {c₁ c₂ : ℕ → G.EdgeLabeling (Fin M)} {t : ℕ}
    (hc : ∀ τ < t, c₁ τ = c₂ τ) :
    syncEncoded G s γ p x₀ a₀ c₁ t = syncEncoded G s γ p x₀ a₀ c₂ t := by
  ext i k
  rw [syncEncoded_def, syncEncoded_def, syncState_def, syncState_def, syncCoeff_def, syncCoeff_def,
    syncStateCoeffRun_congr_lt G s γ p x₀ a₀ hc]

/-- Lagrange state reconstruction along the synchronization trajectory: for any subset
$\mathcal{I} \subseteq [M]$ with $|\mathcal{I}| \ge p_i + 1$, `reconstructState s I` recovers
`syncState` at every time $t \in \mathbb{N}$. -/
theorem reconstructState_syncEncoded (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {s : Fin M → ℝ} (hs : Function.Injective s) (γ : ℝ) (p : Fin N → ℕ)
    (x₀ : Fin N → ℝ) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M))
    (t : ℕ) (i : Fin N) {I : Finset (Fin M)} (hI : p i + 1 ≤ I.card) :
    reconstructState s I (syncEncoded G s γ p x₀ a₀ c t i) = syncState G s γ p x₀ a₀ c t i := by
  rw [syncEncoded_def]
  exact reconstructState_encodeState hs hI _ _

/-- Edge-message encoding map $\mathcal{R}_t^{\ell i}(x_i) = f_i(s_{c_{i\ell}(t)})$ induced by a
channel assignment $c$ on graph $G$. -/
def syncEdgeEncoding (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (s : Fin M → ℝ)
    (p : Fin N → ℕ) (c : G.EdgeLabeling (Fin M)) (dflt : Fin M) :
    ∀ i : Fin N, ℝ → (Fin (p i) → ℝ) → Fin N → ℝ :=
  fun i x a ℓ ↦ encodeState s x a (if h : G.Adj i ℓ then c ⟨s(i, ℓ), h⟩ else dflt)

theorem syncEdgeEncoding_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (s : Fin M → ℝ)
    (p : Fin N → ℕ) (c : G.EdgeLabeling (Fin M)) (dflt : Fin M) :
    syncEdgeEncoding G s p c dflt =
      fun i x a ℓ ↦ encodeState s x a (if h : G.Adj i ℓ then c ⟨s(i, ℓ), h⟩ else dflt) := by
  rfl

@[simp, grind =]
theorem syncEdgeEncoding_apply_of_adj (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p : Fin N → ℕ) (c : G.EdgeLabeling (Fin M)) (dflt : Fin M)
    (i : Fin N) (x : ℝ) (a : Fin (p i) → ℝ) {ℓ : Fin N} (h : G.Adj i ℓ) :
    syncEdgeEncoding G s p c dflt i x a ℓ = encodeState s x a (c ⟨s(i, ℓ), h⟩) := by
  simp [syncEdgeEncoding, h]

/-- Under injective non-zero channel keys and any proper edge-channel coloring $c$ (such as those
generated at every step by the handshake procedure), `syncEdgeEncoding` has exact privacy degree
$p$. -/
theorem hasExactPrivacyDegree_syncEdgeEncoding (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {s : Fin M → ℝ} (hs : Function.Injective s) (hs0 : ∀ k : Fin M, s k ≠ 0)
    (p : Fin N → ℕ) {c : G.EdgeLabeling (Fin M)} (hc : G.IsProperEdgeColoring c) (dflt : Fin M) :
    HasExactPrivacyDegree G p (syncEdgeEncoding G s p c dflt) := by
  rw [syncEdgeEncoding_def]
  exact hasExactPrivacyDegree_encodeState G p hs hs0
    (injOn_neighborSet_of_isProperEdgeColoring hc dflt)

/-- Neighbor-indexed Lagrange state reconstruction for `syncEdgeEncoding`: under injective
channel keys $s$ and a proper edge-channel coloring $c$, any neighbor subset
$I \subseteq \mathcal{N}_i$ with $|I| \ge p_i + 1$ recovers $x$ from
`syncEdgeEncoding G s p c dflt i x a`. -/
theorem reconstructNeighborState_syncEdgeEncoding (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {s : Fin M → ℝ} (hs : Function.Injective s) (p : Fin N → ℕ)
    {c : G.EdgeLabeling (Fin M)} (hc : G.IsProperEdgeColoring c) (dflt : Fin M)
    (i : Fin N) {I : Finset (Fin N)} (hI_adj : ∀ ℓ ∈ I, G.Adj i ℓ)
    (hI_card : p i + 1 ≤ I.card) (x : ℝ) (a : Fin (p i) → ℝ) :
    reconstructNeighborState s (fun ℓ ↦ if h : G.Adj i ℓ then c ⟨s(i, ℓ), h⟩ else dflt) I
      (syncEdgeEncoding G s p c dflt i x a) = x := by
  have hI_sub : (I : Set (Fin N)) ⊆ G.neighborSet i := fun ℓ hℓ ↦
    (G.mem_neighborSet i ℓ).mpr (hI_adj ℓ hℓ)
  have hci : Set.InjOn (fun ℓ ↦ if h : G.Adj i ℓ then c ⟨s(i, ℓ), h⟩ else dflt) I :=
    (injOn_neighborSet_of_isProperEdgeColoring hc dflt i).mono hI_sub
  exact reconstructNeighborState_encodeState hs hci hI_card x a

/-- On adjacent vertices $G.\mathrm{Adj}\,i\,\ell$, `syncEdgeEncoding` is independent of the
fallback channel `dflt`. -/
theorem syncEdgeEncoding_congr_dflt (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p : Fin N → ℕ) (c : G.EdgeLabeling (Fin M)) (dflt₁ dflt₂ : Fin M)
    (i : Fin N) (x : ℝ) (a : Fin (p i) → ℝ) {ℓ : Fin N} (h : G.Adj i ℓ) :
    syncEdgeEncoding G s p c dflt₁ i x a ℓ = syncEdgeEncoding G s p c dflt₂ i x a ℓ := by
  rw [syncEdgeEncoding_apply_of_adj G s p c dflt₁ i x a h,
    syncEdgeEncoding_apply_of_adj G s p c dflt₂ i x a h]

private lemma hasPrivacyDegree_congr_adj (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {α : Fin N → Type*} {R₁ R₂ : ∀ i : Fin N, ℝ → α i → Fin N → ℝ}
    (hR : ∀ (i : Fin N) (x : ℝ) (a : α i) {ℓ : Fin N}, G.Adj i ℓ → R₁ i x a ℓ = R₂ i x a ℓ) :
    HasPrivacyDegree G p R₁ ↔ HasPrivacyDegree G p R₂ := by
  have himp : ∀ {S₁ S₂ : ∀ i : Fin N, ℝ → α i → Fin N → ℝ},
      (∀ (i : Fin N) (x : ℝ) (a : α i) {ℓ : Fin N}, G.Adj i ℓ → S₁ i x a ℓ = S₂ i x a ℓ) →
      HasPrivacyDegree G p S₁ → HasPrivacyDegree G p S₂ := by
    intro S₁ S₂ hS hpriv
    rw [hasPrivacyDegree_iff] at hpriv ⊢
    intro i I hI_adj hI_card
    obtain ⟨h1, h2⟩ := hpriv i I hI_adj hI_card
    refine ⟨fun x a x' ↦ ?_, fun m x₁' x₂' ↦ ?_⟩
    · obtain ⟨a', ha'⟩ := h1 x a x'
      exact ⟨a', fun ℓ hℓ ↦
        (hS i x' a' (hI_adj ℓ hℓ)).symm.trans ((ha' ℓ hℓ).trans (hS i x a (hI_adj ℓ hℓ)))⟩
    · obtain ⟨e⟩ := h2 m x₁' x₂'
      have hiff : ∀ (x' : ℝ) (a' : α i),
          (∀ ℓ ∈ I, S₂ i x' a' ℓ = m ℓ) ↔ (∀ ℓ ∈ I, S₁ i x' a' ℓ = m ℓ) := fun x' a' ↦
        ⟨fun h ℓ hℓ ↦ (hS i x' a' (hI_adj ℓ hℓ)).trans (h ℓ hℓ),
          fun h ℓ hℓ ↦ (hS i x' a' (hI_adj ℓ hℓ)).symm.trans (h ℓ hℓ)⟩
      exact ⟨(Equiv.subtypeEquivRight (hiff x₁')).trans
        (e.trans (Equiv.subtypeEquivRight (hiff x₂')).symm)⟩
  exact ⟨himp hR, himp fun i x a _ h ↦ (hR i x a h).symm⟩

private lemma hasExactPrivacyDegree_congr_adj (G : SimpleGraph (Fin N)) (p : Fin N → ℕ)
    {α : Fin N → Type*} {R₁ R₂ : ∀ i : Fin N, ℝ → α i → Fin N → ℝ}
    (hR : ∀ (i : Fin N) (x : ℝ) (a : α i) {ℓ : Fin N}, G.Adj i ℓ → R₁ i x a ℓ = R₂ i x a ℓ) :
    HasExactPrivacyDegree G p R₁ ↔ HasExactPrivacyDegree G p R₂ := by
  have himp : ∀ {S₁ S₂ : ∀ i : Fin N, ℝ → α i → Fin N → ℝ},
      (∀ (i : Fin N) (x : ℝ) (a : α i) {ℓ : Fin N}, G.Adj i ℓ → S₁ i x a ℓ = S₂ i x a ℓ) →
      HasExactPrivacyDegree G p S₁ → HasExactPrivacyDegree G p S₂ := by
    intro S₁ S₂ hS hex
    rw [hasExactPrivacyDegree_iff] at hex ⊢
    rcases hex with ⟨hpriv, hex⟩
    refine ⟨(hasPrivacyDegree_congr_adj G p hS).mp hpriv, fun i I hI_adj hI_card ↦ ?_⟩
    obtain ⟨reconstruct, hloc, hrec⟩ := hex i I hI_adj hI_card
    exact ⟨reconstruct, hloc, fun x a ↦
      (hloc (S₂ i x a) (S₁ i x a) fun ℓ hℓ ↦ (hS i x a (hI_adj ℓ hℓ)).symm).trans (hrec x a)⟩
  exact ⟨himp hR, himp fun i x a _ h ↦ (hR i x a h).symm⟩

/-- `HasPrivacyDegree` for `syncEdgeEncoding` is independent of the fallback channel `dflt`. -/
theorem hasPrivacyDegree_syncEdgeEncoding_iff_dflt (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p : Fin N → ℕ) (c : G.EdgeLabeling (Fin M)) (dflt₁ dflt₂ : Fin M) :
    HasPrivacyDegree G p (syncEdgeEncoding G s p c dflt₁) ↔
      HasPrivacyDegree G p (syncEdgeEncoding G s p c dflt₂) :=
  hasPrivacyDegree_congr_adj G p fun i x a _ h ↦
    syncEdgeEncoding_congr_dflt G s p c dflt₁ dflt₂ i x a h

/-- `HasExactPrivacyDegree` for `syncEdgeEncoding` is independent of the fallback channel
`dflt`. -/
theorem hasExactPrivacyDegree_syncEdgeEncoding_iff_dflt (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s : Fin M → ℝ) (p : Fin N → ℕ) (c : G.EdgeLabeling (Fin M))
    (dflt₁ dflt₂ : Fin M) :
    HasExactPrivacyDegree G p (syncEdgeEncoding G s p c dflt₁) ↔
      HasExactPrivacyDegree G p (syncEdgeEncoding G s p c dflt₂) :=
  hasExactPrivacyDegree_congr_adj G p fun i x a _ h ↦
    syncEdgeEncoding_congr_dflt G s p c dflt₁ dflt₂ i x a h

/-- Coordinate-wise $d$-dimensional edge-message encoding map induced by channel assignment $c$
on graph $G$ (Remark 7). -/
def syncEdgeEncodingVec {d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (s : Fin M → ℝ)
    (p : Fin N → ℕ) (c : G.EdgeLabeling (Fin M)) (dflt : Fin M) :
    ∀ i : Fin N, (Fin d → ℝ) → (Fin d → Fin (p i) → ℝ) → Fin N → Fin d → ℝ :=
  fun i x a ℓ coord ↦ syncEdgeEncoding G s p c dflt i (x coord) (a coord) ℓ

theorem syncEdgeEncodingVec_def {d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p : Fin N → ℕ) (c : G.EdgeLabeling (Fin M)) (dflt : Fin M) :
    syncEdgeEncodingVec (d := d) G s p c dflt =
      fun i (x : Fin d → ℝ) (a : Fin d → Fin (p i) → ℝ) ℓ coord ↦
        syncEdgeEncoding G s p c dflt i (x coord) (a coord) ℓ := by
  rfl

@[simp, grind =]
theorem syncEdgeEncodingVec_apply_of_adj {d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p : Fin N → ℕ) (c : G.EdgeLabeling (Fin M)) (dflt : Fin M)
    (i : Fin N) (x : Fin d → ℝ) (a : Fin d → Fin (p i) → ℝ) {ℓ : Fin N} (h : G.Adj i ℓ)
    (coord : Fin d) :
    syncEdgeEncodingVec G s p c dflt i x a ℓ coord =
      encodeState s (x coord) (a coord) (c ⟨s(i, ℓ), h⟩) := by
  simp [syncEdgeEncodingVec, h]

/-- Under injective non-zero channel keys and any proper edge-channel coloring $c$,
`syncEdgeEncodingVec` has vector privacy degree $p$ on $\mathbb{R}^d$ (Remark 7). -/
theorem hasPrivacyDegreeVec_syncEdgeEncodingVec {d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {s : Fin M → ℝ} (hs : Function.Injective s) (hs0 : ∀ k : Fin M, s k ≠ 0)
    (p : Fin N → ℕ) {c : G.EdgeLabeling (Fin M)} (hc : G.IsProperEdgeColoring c) (dflt : Fin M) :
    HasPrivacyDegreeVec G p (syncEdgeEncodingVec (d := d) G s p c dflt) := by
  rw [syncEdgeEncodingVec_def]
  exact hasPrivacyDegreeVec_encodeState G p hs hs0
    (injOn_neighborSet_of_isProperEdgeColoring hc dflt)

/-- Under injective non-zero channel keys and any proper edge-channel coloring $c$,
`syncEdgeEncodingVec` has exact vector privacy degree $p$ on $\mathbb{R}^d$ (Remark 7). -/
theorem hasExactPrivacyDegreeVec_syncEdgeEncodingVec {d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {s : Fin M → ℝ} (hs : Function.Injective s) (hs0 : ∀ k : Fin M, s k ≠ 0)
    (p : Fin N → ℕ) {c : G.EdgeLabeling (Fin M)} (hc : G.IsProperEdgeColoring c) (dflt : Fin M) :
    HasExactPrivacyDegreeVec G p (syncEdgeEncodingVec (d := d) G s p c dflt) := by
  rw [syncEdgeEncodingVec_def]
  exact hasExactPrivacyDegreeVec_encodeState G p hs hs0
    (injOn_neighborSet_of_isProperEdgeColoring hc dflt)

end SyncTrajectory

/-! ### 3. Stacked Channel/Agent Vectors, Permutation Mapping, and Matrix $G$ -/

section StackedPermutation

variable {N M : ℕ}

/-- Channel-major stacked vector $r = ((r^1)^T, \dots, (r^M)^T)$ indexed by `Fin M × Fin N`. -/
def stackedEncoded (r : Fin N → Fin M → ℝ) : Fin M × Fin N → ℝ :=
  fun ki ↦ r ki.2 ki.1

theorem stackedEncoded_def (r : Fin N → Fin M → ℝ) :
    stackedEncoded r = fun ki ↦ r ki.2 ki.1 := by
  rfl

@[simp, grind =]
theorem stackedEncoded_apply (r : Fin N → Fin M → ℝ) (k : Fin M) (i : Fin N) :
    stackedEncoded r (k, i) = r i k := by
  rfl

/-- Agent-major stacked vector $r_a = (r_1^T, \dots, r_N^T)$ indexed by `Fin N × Fin M`. -/
def stackedEncodedAgent (r : Fin N → Fin M → ℝ) : Fin N × Fin M → ℝ :=
  fun ik ↦ r ik.1 ik.2

theorem stackedEncodedAgent_def (r : Fin N → Fin M → ℝ) :
    stackedEncodedAgent r = fun ik ↦ r ik.1 ik.2 := by
  rfl

@[simp, grind =]
theorem stackedEncodedAgent_apply (r : Fin N → Fin M → ℝ) (i : Fin N) (k : Fin M) :
    stackedEncodedAgent r (i, k) = r i k := by
  rfl

/-- Applying the commutation matrix `Matrix.kroneckerComm ℝ (Fin N) (Fin M)` maps channel-major
stacked vectors to agent-major stacked vectors: $r_a = G r$. -/
@[simp]
theorem kroneckerComm_mulVec_stackedEncoded (r : Fin N → Fin M → ℝ) :
    Matrix.kroneckerComm ℝ (Fin N) (Fin M) *ᵥ stackedEncoded r = stackedEncodedAgent r := by
  rw [Matrix.mulVec_kroneckerComm]
  ext ⟨i, k⟩
  rfl

/-- Flattened channel-major stacked vector in $\mathbb{R}^{MN}$ (`Fin (M * N) → ℝ`). -/
def stackedEncodedFlat (r : Fin N → Fin M → ℝ) : Fin (M * N) → ℝ :=
  fun ℓ ↦ stackedEncoded r (finProdFinEquiv.symm ℓ)

theorem stackedEncodedFlat_def (r : Fin N → Fin M → ℝ) :
    stackedEncodedFlat r = fun ℓ ↦ stackedEncoded r (finProdFinEquiv.symm ℓ) := by
  rfl

@[simp, grind =]
theorem stackedEncodedFlat_finProdFinEquiv (r : Fin N → Fin M → ℝ) (k : Fin M) (i : Fin N) :
    stackedEncodedFlat r (finProdFinEquiv (k, i)) = r i k := by
  simp [stackedEncodedFlat]

/-- Flattened agent-major stacked vector $r_a \in \mathbb{R}^{MN}$ (`Fin (M * N) → ℝ`). -/
def stackedEncodedAgentFlat (r : Fin N → Fin M → ℝ) : Fin (M * N) → ℝ :=
  fun ℓ ↦ stackedEncodedAgent r (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm M N) ℓ))

theorem stackedEncodedAgentFlat_def (r : Fin N → Fin M → ℝ) :
    stackedEncodedAgentFlat r =
      fun ℓ ↦ stackedEncodedAgent r (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm M N) ℓ)) := by
  rfl

/-- Explicit 1-based floor/ceiling permutation formula
$\pi(\ell) = (\ell - M \lfloor (\ell - 1)/M \rfloor - 1) N + \lceil \ell / M \rceil$. -/
def permMapFormula (N M ℓ : ℤ) : ℤ :=
  (ℓ - M * ⌊((ℓ - 1 : ℤ) : ℚ) / (M : ℚ)⌋ - 1) * N + ⌈(ℓ : ℚ) / (M : ℚ)⌉

theorem permMapFormula_def (N M ℓ : ℤ) :
    permMapFormula N M ℓ =
      (ℓ - M * ⌊((ℓ - 1 : ℤ) : ℚ) / (M : ℚ)⌋ - 1) * N + ⌈(ℓ : ℚ) / (M : ℚ)⌉ := by
  rfl

/-- Zero-based permutation equivalence on `Fin (M * N)` converting agent-major flat index
`i * M + k` to channel-major flat index `k * N + i`. -/
def permEquiv (N M : ℕ) : Fin (M * N) ≃ Fin (M * N) :=
  (finCongr (Nat.mul_comm M N)).trans
    (finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin N) (Fin M)).trans finProdFinEquiv))

theorem permEquiv_def (N M : ℕ) :
    permEquiv N M =
      (finCongr (Nat.mul_comm M N)).trans
        (finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin N) (Fin M)).trans finProdFinEquiv)) := by
  rfl

/-- Exact agreement between the 0-based equivalence `permEquiv N M` and the 1-based floor/ceiling
formula `permMapFormula` for all $\ell \in [MN]$. -/
theorem permEquiv_coe_add_one_eq_permMapFormula {N M : ℕ} (hM : 1 ≤ M) (ℓ : Fin (M * N)) :
    ((permEquiv N M ℓ : ℕ) : ℤ) + 1 = permMapFormula (N : ℤ) (M : ℤ) ((ℓ : ℕ) + 1) := by
  let ik : Fin N × Fin M := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm M N) ℓ)
  let i : Fin N := ik.1
  let k : Fin M := ik.2
  have hik : finProdFinEquiv (i, k) = Fin.cast (Nat.mul_comm M N) ℓ :=
    finProdFinEquiv.apply_symm_apply _
  have hℓ_val : (ℓ : ℕ) = k.1 + M * i.1 := by
    have hval := congrArg Fin.val hik
    exact hval.symm
  have hperm_val : (permEquiv N M ℓ : ℕ) = i.1 + N * k.1 := rfl
  have hM_pos_q : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hM_ne_q : (M : ℚ) ≠ 0 := hM_pos_q.ne'
  have hk_lt_q : (k.1 : ℚ) < (M : ℚ) := Nat.cast_lt.mpr k.2
  have hk_nn_q : (0 : ℚ) ≤ (k.1 : ℚ) := Nat.cast_nonneg k.1
  have hfloor : ⌊(((ℓ : ℕ) : ℚ) / (M : ℚ))⌋ = (i.1 : ℤ) := by
    have harg : ((ℓ : ℕ) : ℚ) / (M : ℚ) = (i.1 : ℚ) + (k.1 : ℚ) / (M : ℚ) := by
      push_cast [hℓ_val]
      field_simp [hM_ne_q]
      ring
    rw [harg, Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · push_cast
      linarith [div_nonneg hk_nn_q hM_pos_q.le]
    · push_cast
      have hdiv_lt : (k.1 : ℚ) / (M : ℚ) < 1 := (div_lt_one hM_pos_q).mpr hk_lt_q
      linarith
  have hceil : ⌈((((ℓ : ℕ) : ℚ) + 1) / (M : ℚ))⌉ = (i.1 : ℤ) + 1 := by
    have harg : (((ℓ : ℕ) : ℚ) + 1) / (M : ℚ) =
        (i.1 : ℚ) + ((k.1 : ℚ) + 1) / (M : ℚ) := by
      push_cast [hℓ_val]
      field_simp [hM_ne_q]
      ring
    rw [harg, Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩
    · push_cast
      have hpos : (0 : ℚ) < ((k.1 : ℚ) + 1) / (M : ℚ) := div_pos (by linarith) hM_pos_q
      linarith
    · push_cast
      have hle_M : (k.1 : ℚ) + 1 ≤ (M : ℚ) := by exact_mod_cast Nat.succ_le_of_lt k.2
      have hdiv_le : ((k.1 : ℚ) + 1) / (M : ℚ) ≤ 1 := (div_le_one hM_pos_q).mpr hle_M
      linarith
  rw [permMapFormula_def]
  have hsub1 : ((((ℓ : ℕ) + 1 : ℤ) - 1 : ℤ) : ℚ) = ((ℓ : ℕ) : ℚ) := by push_cast; ring
  have hadd1 : (((ℓ : ℕ) + 1 : ℤ) : ℚ) = ((ℓ : ℕ) : ℚ) + 1 := by push_cast; rfl
  have hcastM : (((M : ℕ) : ℤ) : ℚ) = (M : ℚ) := by push_cast; rfl
  rw [hsub1, hadd1, hcastM, hfloor, hceil, hperm_val, hℓ_val]
  push_cast
  ring

/-- Flattened $MN \times MN$ orthogonal permutation matrix $G$ with $\ell$-th row $e_{\pi(\ell)}$.
-/
def permMatrixGFlat (N M : ℕ) : Matrix (Fin (M * N)) (Fin (M * N)) ℝ :=
  Matrix.of fun ℓ j ↦ if j = permEquiv N M ℓ then 1 else 0

theorem permMatrixGFlat_def (N M : ℕ) :
    permMatrixGFlat N M = Matrix.of fun ℓ j ↦ if j = permEquiv N M ℓ then 1 else 0 := by
  rfl

@[simp, grind =]
theorem permMatrixGFlat_apply (N M : ℕ) (ℓ j : Fin (M * N)) :
    permMatrixGFlat N M ℓ j = if j = permEquiv N M ℓ then 1 else 0 := by
  rfl

/-- Action of `permMatrixGFlat` on any flat vector $v \in \mathbb{R}^{MN}$:
$(G v)_\ell = v_{\pi(\ell)}$. -/
@[simp, grind =]
theorem permMatrixGFlat_mulVec (N M : ℕ) (v : Fin (M * N) → ℝ) (ℓ : Fin (M * N)) :
    (permMatrixGFlat N M *ᵥ v) ℓ = v (permEquiv N M ℓ) := by
  simp [permMatrixGFlat, mulVec, dotProduct]

/-- Action of $(G)^T$ on any flat vector $w \in \mathbb{R}^{MN}$:
$(G^T w)_j = w_{\pi^{-1}(j)}$. -/
@[simp, grind =]
theorem transpose_permMatrixGFlat_mulVec (N M : ℕ) (w : Fin (M * N) → ℝ) (j : Fin (M * N)) :
    ((permMatrixGFlat N M)ᵀ *ᵥ w) j = w ((permEquiv N M).symm j) := by
  rw [mulVec, dotProduct]
  rw [Finset.sum_eq_single ((permEquiv N M).symm j)]
  · simp [permMatrixGFlat]
  · intro ℓ _ hne
    have hne' : j ≠ permEquiv N M ℓ := fun h ↦ hne ((permEquiv N M).symm_apply_eq.mpr h).symm
    simp [permMatrixGFlat, hne']
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Orthogonality of $G$: $G^T G = I_{MN}$. -/
@[simp]
theorem transpose_permMatrixGFlat_mul_self (N M : ℕ) :
    (permMatrixGFlat N M)ᵀ * permMatrixGFlat N M = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single ((permEquiv N M).symm i)]
  · simp only [transpose_apply, permMatrixGFlat_apply, Equiv.apply_symm_apply, ↓reduceIte,
      one_mul]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  · intro ℓ _ hne
    have hne' : i ≠ permEquiv N M ℓ := fun h ↦ hne ((permEquiv N M).symm_apply_eq.mpr h).symm
    simp [permMatrixGFlat, hne']
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Orthogonality of $G$: $G G^T = I_{MN}$. -/
@[simp]
theorem permMatrixGFlat_mul_transpose_self (N M : ℕ) :
    permMatrixGFlat N M * (permMatrixGFlat N M)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (permEquiv N M i)]
  · simp only [transpose_apply, permMatrixGFlat_apply, ↓reduceIte, one_mul,
      (permEquiv N M).injective.eq_iff]
  · intro k _ hne
    simp [permMatrixGFlat, hne]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Applying $G$ to the channel-major flat state vector yields the agent-major flat state vector:
$r_a = G r$. -/
@[simp]
theorem permMatrixGFlat_mulVec_stackedEncodedFlat (r : Fin N → Fin M → ℝ) :
    permMatrixGFlat N M *ᵥ stackedEncodedFlat r = stackedEncodedAgentFlat r := by
  ext ℓ
  simp [permEquiv, stackedEncodedFlat, stackedEncodedAgentFlat, stackedEncoded,
    stackedEncodedAgent]

/-- Concrete evaluation of $\pi(1), \dots, \pi(6) = (1, 3, 5, 2, 4, 6)$ for $N = 2$, $M = 3$. -/
theorem permMapFormula_example_two_three :
    permMapFormula 2 3 1 = 1 ∧
      permMapFormula 2 3 2 = 3 ∧
      permMapFormula 2 3 3 = 5 ∧
      permMapFormula 2 3 4 = 2 ∧
      permMapFormula 2 3 5 = 4 ∧
      permMapFormula 2 3 6 = 6 := by
  simp only [permMapFormula_def]
  norm_num

/-- Concrete $6$-vector reordering $G r = (r_1^1, r_1^2, r_1^3, r_2^1, r_2^2, r_2^3)^T$ for
$N = 2$, $M = 3$. -/
theorem permMatrixGFlat_mulVec_example_two_three (r11 r12 r21 r22 r31 r32 : ℝ) :
    permMatrixGFlat 2 3 *ᵥ ![r11, r12, r21, r22, r31, r32] =
      ![r11, r21, r31, r12, r22, r32] := by
  ext ℓ
  rw [permMatrixGFlat_mulVec]
  fin_cases ℓ <;> rfl

end StackedPermutation

end Papers.arxiv_2103_03432

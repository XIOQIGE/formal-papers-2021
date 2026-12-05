module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Italo Atzeni, Laura
   Cottatellucci, David Gesbert, "Enforcing Statistical Orthogonality in Massive MIMO Systems
   via Covariance Shaping", arXiv:2106.07952 (v2), https://arxiv.org/abs/2106.07952. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BlockGaussSeidel.MultiBlock
public import Papers.arxiv_2106_07952.OptimizationTwoUE

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Multi-UE Covariance Shaping Optimization (Problem (P2), Algorithm 2, and Proposition 3)

Formalizes the general `K`-UE covariance shaping problem `(P2)`, the multi-UE slice
equivalence (Eq. (33)), closed-form generalized eigenvector update (Eq. (34)), smoothness away
from zero, Algorithm 2 with exact step size `α = 1`, Proposition 3
via Bertsekas's block coordinate descent theorem on rank-one projective matrices `v vᴴ` (plus
unconditional stationarity for `K = 2`), and explicit counterexamples showing why damped updates
`α ∈ (0, 1)` in Step `S.3` of Algorithm 2 (`main.tex:442`) violate unit-norm feasibility and
monotone descent from Section IV.B of Mursia, Atzeni, Cottatellucci, and Gesbert
(`arXiv:2106.07952v2`) under standard Lean axioms:

1. **Problem `(P2)` and smoothness**: `multiUEObjective`, its `[0, K * (K - 1)]` bounds, `K = 2`
   reduction `multiUEObjective_finTwo_eq_two_mul`, nonzero complex coordinate scaling invariance
   `multiUEObjective_update_smul`, `ContDiffAt ℝ ⊤` smoothness and Fréchet differentiability away
   from coordinate zeros, and continuity on products of unit spheres.
2. **Coordinate slice equivalence and update**: `multiUESliceNum`, block-covariance expansion
   `multiUESliceNum_eq_block_sum`, Hermiticity, positive semidefiniteness, slice equivalence
   `multiUEObjective_update_eq_rayleigh`, and unit generalized eigenvector update
   `multiUESliceMinVec` globally minimizing the `k`-th slice over the unit sphere, punctured unit
   ball, and nonzero vectors.
3. **Algorithm 2 and Proposition 3**: cyclic sequential sweep `algA2Seq` (exact `α = 1`), sphere
   feasibility, verification of `Optimization.IsMultiBlockGSSeq` on the product of unit spheres,
   monotone objective descent, cluster-point existence, Bertsekas blockwise global optimality and
   vanishing total Fréchet derivative `fderiv ℝ (multiUEObjective Cov) v* = 0` under uniqueness up
   to unit-modulus complex phase (`prop_multiUE_algA2`), and unconditional optimality/stationarity
   for `K = 2` (`prop_multiUE_algA2_finTwo`).
4. **Damped Algorithm 2 (`α ∈ (0, 1)`) counterexamples**: norm shrinkage
   `algA2DampedUpdate_not_mem_sphere`, zero collapse `algA2Damped_zero_collapse`, and the
   positive-definite `(M = 2, N = 2, K = 2)` witness `algA2Damped_strict_ascent_witness` showing
   strict objective increase `31 / 22 < 647 / 440` even when `Re ⟪v★, v_{k}^{(n-1)}⟫ > 0` and
   even after renormalizing to the unit sphere.

## Main declarations

- `Papers.arxiv_2106_07952.multiUEObjective`,
  `Papers.arxiv_2106_07952.multiUEObjective_def`,
  `Papers.arxiv_2106_07952.multiUEObjective_nonneg`,
  `Papers.arxiv_2106_07952.multiUEObjective_le`,
  `Papers.arxiv_2106_07952.multiUEObjective_finTwo_eq_two_mul`,
  `Papers.arxiv_2106_07952.multiUEObjective_update_smul`,
  `Papers.arxiv_2106_07952.contDiffAt_multiUEObjective`,
  `Papers.arxiv_2106_07952.differentiableAt_multiUEObjective`,
  `Papers.arxiv_2106_07952.continuousOn_multiUEObjective_nonzero`,
  `Papers.arxiv_2106_07952.continuousOn_multiUEObjective_sphere`.
- `Papers.arxiv_2106_07952.multiUESliceNum`,
  `Papers.arxiv_2106_07952.multiUESliceNum_def`,
  `Papers.arxiv_2106_07952.multiUESliceNum_eq_block_sum`,
  `Papers.arxiv_2106_07952.multiUESliceNum_isHermitian`,
  `Papers.arxiv_2106_07952.multiUESliceNum_posSemidef`,
  `Papers.arxiv_2106_07952.multiUERestObj`,
  `Papers.arxiv_2106_07952.multiUERestObj_def`,
  `Papers.arxiv_2106_07952.multiUEObjective_update_eq_rayleigh`,
  `Papers.arxiv_2106_07952.multiUESliceMinVec`,
  `Papers.arxiv_2106_07952.norm_multiUESliceMinVec`,
  `Papers.arxiv_2106_07952.multiUESliceMinVec_eigenvector`,
  `Papers.arxiv_2106_07952.isMinOn_nonzero_multiUESliceMinVec`,
  `Papers.arxiv_2106_07952.isMinOn_sphere_multiUESliceMinVec`,
  `Papers.arxiv_2106_07952.isMinOn_puncturedBall_multiUESliceMinVec`.
- `Papers.arxiv_2106_07952.algA2StepK`,
  `Papers.arxiv_2106_07952.algA2SweepAux`,
  `Papers.arxiv_2106_07952.algA2Sweep`,
  `Papers.arxiv_2106_07952.algA2Seq`,
  `Papers.arxiv_2106_07952.algA2Seq_mem_sphere`,
  `Papers.arxiv_2106_07952.isMultiBlockGSSeq_algA2Seq_sphere`,
  `Papers.arxiv_2106_07952.prop_multiUE_algA2`,
  `Papers.arxiv_2106_07952.prop_multiUE_algA2_finTwo`.
- `Papers.arxiv_2106_07952.algA2DampedUpdate`,
  `Papers.arxiv_2106_07952.algA2DampedUpdate_not_mem_sphere`,
  `Papers.arxiv_2106_07952.algA2Damped_zero_collapse`,
  `Papers.arxiv_2106_07952.algA2Damped_strict_ascent_witness`.

## Source correspondence

`arXiv:2106.07952v2`, Section IV.B:
- Problem `(P2)`: `multiUEObjective`, `multiUEObjective_nonneg`, `multiUEObjective_le`,
  `multiUEObjective_finTwo_eq_two_mul`.
- Eqs. (33)–(34): `multiUESliceNum`, `multiUESliceNum_eq_block_sum`,
  `multiUEObjective_update_eq_rayleigh`, `multiUESliceMinVec`, `multiUESliceMinVec_eigenvector`,
  `isMinOn_sphere_multiUESliceMinVec`, `isMinOn_puncturedBall_multiUESliceMinVec`.
- Algorithm 2 (`α = 1`) & Proposition 3: `algA2StepK`, `algA2Sweep`, `algA2Seq`,
  `algA2Seq_mem_sphere`, `isMultiBlockGSSeq_algA2Seq_sphere`, `prop_multiUE_algA2`,
  `prop_multiUE_algA2_finTwo`.
- Algorithm 2 Step `S.3` (`α ∈ (0, 1)`, `main.tex:442`): `algA2DampedUpdate`,
  `algA2DampedUpdate_not_mem_sphere`, `algA2Damped_zero_collapse`,
  `algA2Damped_strict_ascent_witness`.

## Formalization notes

In Algorithm 2 (Step `S.3`, `main.tex:442`), the convex combination
`v_k^(n) = α v_k★ + (1 - α) v_k^(n-1)` for `α ∈ (0, 1)` omits unit-norm renormalization, collapses
to `0` when `α = 1/2` and `v_k★ = -v_k^(n-1)` (note both `±v_k★` solve Eq. (33)), and can
strictly increase the objective even when `Re ⟪v_k★, v_k^(n-1)⟫ > 0` and even after unit
renormalization (`algA2Damped_strict_ascent_witness`); only `α = 1` guarantees monotone descent in
Proposition 3. Furthermore, because `multiUEObjective` is invariant under per-UE phase rotations
`v_k ↦ c • v_k` (`‖c‖ = 1`), Bertsekas's slice-uniqueness condition for `K ≥ 3` holds on the
projective quotient `S^{2N-1} / U(1)` (uniqueness up to unit-modulus complex phase).
-/

public section

open Bornology Filter Metric Set
open scoped ComplexOrder InnerProductSpace Matrix Topology

namespace Papers.arxiv_2106_07952

section ProblemP2

variable {M N K : ℕ}

/-- Multi-UE covariance shaping objective `∑_{k ≠ j} δ(v_k, v_j)` for problem `(P2)` (`eq:P2`). -/
noncomputable def multiUEObjective
    (Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) : ℝ :=
  ∑ k : Fin K, ∑ j ∈ Finset.univ.erase k, spatialCorrelation (Cov k) (Cov j) (v k) (v j)

/-- Definitional unfolding of `multiUEObjective`. -/
theorem multiUEObjective_def
    (Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) :
    multiUEObjective Cov v =
      ∑ k : Fin K, ∑ j ∈ Finset.univ.erase k,
        spatialCorrelation (Cov k) (Cov j) (v k) (v j) := by
  rfl

/-- `multiUEObjective` is nonnegative whenever every UE channel covariance is PSD. -/
theorem multiUEObjective_nonneg
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ k, (Cov k).PosSemidef) (v : Fin K → EuclideanSpace ℂ (Fin N)) :
    0 ≤ multiUEObjective Cov v := by
  rw [multiUEObjective_def]
  exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦
    spatialCorrelation_nonneg (hCov k) (hCov j) (v k) (v j)

/-- `multiUEObjective` is bounded above by `K * (K - 1)` whenever every UE channel covariance is
positive semidefinite. -/
theorem multiUEObjective_le
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ k, (Cov k).PosSemidef) (v : Fin K → EuclideanSpace ℂ (Fin N)) :
    multiUEObjective Cov v ≤ (K : ℝ) * ((K : ℝ) - 1) := by
  cases K with
  | zero => simp [multiUEObjective_def]
  | succ K' =>
    rw [multiUEObjective_def]
    have hinner : ∀ k : Fin (K' + 1),
        (∑ j ∈ Finset.univ.erase k, spatialCorrelation (Cov k) (Cov j) (v k) (v j)) ≤
          ((K' + 1 : ℕ) : ℝ) - 1 := fun k ↦ by
      calc
        (∑ j ∈ Finset.univ.erase k, spatialCorrelation (Cov k) (Cov j) (v k) (v j))
            ≤ ∑ _j ∈ Finset.univ.erase k, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ spatialCorrelation_le_one (hCov k) (hCov j) (v k) (v j)
        _ = ((Finset.univ.erase k).card : ℝ) := by simp
        _ = ((K' : ℕ) : ℝ) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
            simp
        _ = ((K' + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
    calc
      (∑ k : Fin (K' + 1),
          ∑ j ∈ Finset.univ.erase k, spatialCorrelation (Cov k) (Cov j) (v k) (v j))
          ≤ ∑ _k : Fin (K' + 1), (((K' + 1 : ℕ) : ℝ) - 1) :=
            Finset.sum_le_sum fun k _ ↦ hinner k
      _ = ((K' + 1 : ℕ) : ℝ) * (((K' + 1 : ℕ) : ℝ) - 1) := by simp

/-- Specialization of `multiUEObjective` to `K = 2` equals `2 * twoUEObjective`. -/
theorem multiUEObjective_finTwo_eq_two_mul
    (Cov : Fin 2 → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v₁ v₂ : EuclideanSpace ℂ (Fin N)) :
    multiUEObjective Cov ![v₁, v₂] = 2 * twoUEObjective (Cov 0) (Cov 1) (v₁, v₂) := by
  rw [multiUEObjective_def, Fin.sum_univ_two]
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [spatialCorrelation_symm (Cov 1) (Cov 0) v₂ v₁, twoUEObjective_def]
  ring

/-- Invariance of `multiUEObjective` under nonzero complex scaling of a single coordinate block. -/
theorem multiUEObjective_update_smul
    (Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) {c : ℂ} (hc : c ≠ 0)
    (w : EuclideanSpace ℂ (Fin N)) :
    multiUEObjective Cov (Function.update v k (c • w)) =
      multiUEObjective Cov (Function.update v k w) := by
  rw [multiUEObjective_def, multiUEObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  by_cases hik : i = k
  · subst hik
    simp only [Function.update_self, Function.update_of_ne hji]
    exact spatialCorrelation_smul_left (Cov i) (Cov j) hc w (v j)
  · by_cases hjk : j = k
    · subst hjk
      simp only [Function.update_self, Function.update_of_ne hik]
      exact spatialCorrelation_smul_right (Cov i) (Cov j) (v i) hc w
    · simp only [Function.update_of_ne hik, Function.update_of_ne hjk]

/-- `multiUEObjective Cov` is `ContDiffAt ℝ ⊤` at every `v` with all blocks nonzero whenever
every `ueCovariance (Cov k)` is positive definite. -/
theorem contDiffAt_multiUEObjective
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hR : ∀ k, (ueCovariance (Cov k)).PosDef)
    {v : Fin K → EuclideanSpace ℂ (Fin N)} (hv : ∀ k, v k ≠ 0) :
    ContDiffAt ℝ ⊤ (multiUEObjective Cov) v := by
  have hfun : multiUEObjective Cov =
      fun x ↦ ∑ k : Fin K, ∑ j ∈ Finset.univ.erase k,
        twoUEObjective (Cov k) (Cov j) (x k, x j) := by
    ext x
    simp only [multiUEObjective_def, twoUEObjective_def]
  rw [hfun]
  refine ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun j _ ↦ ?_
  have hpair : ContDiff ℝ ⊤
      (fun x : Fin K → EuclideanSpace ℂ (Fin N) ↦ (x k, x j)) :=
    (contDiff_apply ℝ (fun _ : Fin K ↦ EuclideanSpace ℂ (Fin N)) k).prodMk
      (contDiff_apply ℝ (fun _ : Fin K ↦ EuclideanSpace ℂ (Fin N)) j)
  exact (contDiffAt_twoUEObjective (hR k) (hR j) (hv k) (hv j)).comp v hpair.contDiffAt

/-- `multiUEObjective Cov` is real Fréchet differentiable at every `v` with all blocks nonzero
whenever every `ueCovariance (Cov k)` is positive definite. -/
theorem differentiableAt_multiUEObjective
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hR : ∀ k, (ueCovariance (Cov k)).PosDef)
    {v : Fin K → EuclideanSpace ℂ (Fin N)} (hv : ∀ k, v k ≠ 0) :
    DifferentiableAt ℝ (multiUEObjective Cov) v :=
  (contDiffAt_multiUEObjective hR hv).differentiableAt (by simp)

/-- Continuity of `multiUEObjective Cov` on `Set.pi Set.univ (fun _ ↦ {v | v ≠ 0})`. -/
theorem continuousOn_multiUEObjective_nonzero
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hR : ∀ k, (ueCovariance (Cov k)).PosDef) :
    ContinuousOn (multiUEObjective Cov)
      (Set.pi Set.univ fun _ : Fin K ↦ {v : EuclideanSpace ℂ (Fin N) | v ≠ 0}) :=
  fun _ hv ↦ (contDiffAt_multiUEObjective hR fun k ↦ hv k trivial).continuousAt.continuousWithinAt

/-- Continuity of `multiUEObjective Cov` on `Set.pi Set.univ (fun _ ↦ Metric.sphere 0 1)`. -/
theorem continuousOn_multiUEObjective_sphere
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hR : ∀ k, (ueCovariance (Cov k)).PosDef) :
    ContinuousOn (multiUEObjective Cov)
      (Set.pi Set.univ fun _ : Fin K ↦ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :=
  (continuousOn_multiUEObjective_nonzero hR).mono fun _ hv k hk ↦
    ne_zero_of_mem_sphere one_ne_zero ⟨_, hv k hk⟩

end ProblemP2

section MultiUESliceAndMinimizer

variable {M N K : ℕ}

/-- Numerator matrix `∑_{j ≠ k} ∑_{m,n} η_{j,mn}(v_j) Σ_{k,mn}` of the `k`-th slice subproblem
(`eq:P2_2`). -/
noncomputable def multiUESliceNum
    (Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ j ∈ Finset.univ.erase k, twoUESliceNum (Cov k) (Cov j) (v j)

/-- Definitional unfolding of `multiUESliceNum`. -/
theorem multiUESliceNum_def
    (Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    multiUESliceNum Cov v k =
      ∑ j ∈ Finset.univ.erase k, twoUESliceNum (Cov k) (Cov j) (v j) := by
  rfl

/-- Exact block-sum representation matching `eq:P2_2`:
`multiUESliceNum Cov v k = ∑ m, ∑ n, (∑ j ≠ k, η_{j,mn}(v_j)) • covBlock (Cov k) m n`. -/
theorem multiUESliceNum_eq_block_sum
    (Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    multiUESliceNum Cov v k =
      ∑ m : Fin M, ∑ n : Fin M,
        (∑ j ∈ Finset.univ.erase k, etaCoeff (Cov j) (v j) m n) • covBlock (Cov k) m n := by
  rw [multiUESliceNum_def]
  simp_rw [twoUESliceNum_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_smul]

/-- `multiUESliceNum Cov v k` is Hermitian whenever every `Cov j` is Hermitian. -/
theorem multiUESliceNum_isHermitian
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    (multiUESliceNum Cov v k).IsHermitian := by
  rw [multiUESliceNum_def]
  exact Finset.sum_induction (fun j ↦ twoUESliceNum (Cov k) (Cov j) (v j))
    (fun A ↦ A.IsHermitian) (fun _ _ ha hb ↦ ha.add hb) Matrix.isHermitian_zero
    fun j _ ↦ twoUESliceNum_isHermitian (hCov k) (hCov j) (v j)

/-- `multiUESliceNum Cov v k` is positive semidefinite whenever every `Cov j` is PSD. -/
theorem multiUESliceNum_posSemidef
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).PosSemidef)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    (multiUESliceNum Cov v k).PosSemidef := by
  rw [multiUESliceNum_def]
  exact Finset.sum_induction (fun j ↦ twoUESliceNum (Cov k) (Cov j) (v j))
    (fun A ↦ A.PosSemidef) (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
    fun j _ ↦ twoUESliceNum_posSemidef (hCov k) (hCov j) (v j)

/-- Off-`k` terms `∑_{i ≠ k} ∑_{j ∉ {i, k}} δ(v_i, v_j)` independent of block `k`. -/
noncomputable def multiUERestObj
    (Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) : ℝ :=
  ∑ i ∈ Finset.univ.erase k, ∑ j ∈ (Finset.univ.erase i).erase k,
    spatialCorrelation (Cov i) (Cov j) (v i) (v j)

/-- Definitional unfolding of `multiUERestObj`. -/
theorem multiUERestObj_def
    (Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    multiUERestObj Cov v k =
      ∑ i ∈ Finset.univ.erase k, ∑ j ∈ (Finset.univ.erase i).erase k,
        spatialCorrelation (Cov i) (Cov j) (v i) (v j) := by
  rfl

/-- **Coordinate Slice Equivalence (`eq:P2_2`)**: for Hermitian covariances `Cov` with
positive-definite UE receive covariances `ueCovariance (Cov j)`, and `∀ j ≠ k, v j ≠ 0`, varying
block `k` in `multiUEObjective` equals twice the generalized Rayleigh quotient of
`(multiUESliceNum Cov v k, ueCovariance (Cov k))` plus `multiUERestObj Cov v k`. -/
theorem multiUEObjective_update_eq_rayleigh
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian) (hR : ∀ j, (ueCovariance (Cov j)).PosDef)
    {v : Fin K → EuclideanSpace ℂ (Fin N)} {k : Fin K} (hv : ∀ j ≠ k, v j ≠ 0)
    (w : EuclideanSpace ℂ (Fin N)) :
    multiUEObjective Cov (Function.update v k w) =
      2 * Matrix.euclideanGenRayleigh (multiUESliceNum Cov v k) (ueCovariance (Cov k)) w +
        multiUERestObj Cov v k := by
  let S : ℝ := ∑ j ∈ Finset.univ.erase k, spatialCorrelation (Cov k) (Cov j) w (v j)
  have hsplit : multiUEObjective Cov (Function.update v k w) =
      2 * S + multiUERestObj Cov v k := by
    rw [multiUEObjective_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hk_term :
        (∑ j ∈ Finset.univ.erase k,
          spatialCorrelation (Cov k) (Cov j) (Function.update v k w k)
            (Function.update v k w j)) = S := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_self, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hrest_term :
        (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase i,
          spatialCorrelation (Cov i) (Cov j) (Function.update v k w i)
            (Function.update v k w j)) = S + multiUERestObj Cov v k := by
      have hrow : ∀ i ∈ Finset.univ.erase k,
          (∑ j ∈ Finset.univ.erase i,
            spatialCorrelation (Cov i) (Cov j) (Function.update v k w i)
              (Function.update v k w j)) =
            spatialCorrelation (Cov k) (Cov i) w (v i) +
              ∑ j ∈ (Finset.univ.erase i).erase k,
                spatialCorrelation (Cov i) (Cov j) (v i) (v j) := by
        intro i hi
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        have hki : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
        rw [← Finset.add_sum_erase _ _ hki, Function.update_of_ne hik, Function.update_self,
          spatialCorrelation_symm (Cov i) (Cov k) (v i) w]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        rw [Function.update_of_ne hjk]
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, multiUERestObj_def]
    rw [hk_term, hrest_term]
    ring
  rw [hsplit]
  congr 1
  by_cases hw : w = 0
  · subst hw
    have hS0 : S = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simpa only [twoUEObjective_def] using twoUEObjective_zero_left (Cov k) (Cov j) (v j)
    have hR0 :
        Matrix.euclideanGenRayleigh (multiUESliceNum Cov v k) (ueCovariance (Cov k)) 0 = 0 := by
      rw [Matrix.euclideanGenRayleigh_eq_re_inner]
      simp
    rw [hS0, hR0, mul_zero]
  · have hsum_ray : S = ∑ j ∈ Finset.univ.erase k,
        Matrix.euclideanGenRayleigh (twoUESliceNum (Cov k) (Cov j) (v j))
          (ueCovariance (Cov k)) w := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne : v j ≠ 0 := hv j (Finset.mem_erase.mp hj).1
      simpa only [twoUEObjective_def] using
        twoUEObjective_eq_euclideanGenRayleigh_left (hCov j) (hR k) (hR j) hj_ne w
    have hsum_lin :
        (multiUESliceNum Cov v k).toEuclideanLin w =
          ∑ j ∈ Finset.univ.erase k, (twoUESliceNum (Cov k) (Cov j) (v j)).toEuclideanLin w := by
      refine PiLp.ext fun i ↦ ?_
      simp only [multiUESliceNum_def, Matrix.toLpLin_apply, Matrix.sum_mulVec,
        Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_toLp]
    have hsum_re :
        (∑ j ∈ Finset.univ.erase k,
          RCLike.re ⟪w, (twoUESliceNum (Cov k) (Cov j) (v j)).toEuclideanLin w⟫_ℂ) =
          RCLike.re ⟪w, (multiUESliceNum Cov v k).toEuclideanLin w⟫_ℂ := by
      rw [hsum_lin, inner_sum, map_sum]
    rw [hsum_ray]
    simp only [Matrix.euclideanGenRayleigh_eq_re_inner]
    rw [← Finset.sum_div, hsum_re]

/-- Closed-form unit generalized eigenvector `v_k★ = u_min(R_k⁻¹ multiUESliceNum(Cov, v, k))`
solving the `k`-th slice subproblem (`eq:vk_star2`). -/
noncomputable def multiUESliceMinVec [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) : EuclideanSpace ℂ (Fin N) :=
  (multiUESliceNum_isHermitian hCov v k).minGenRayleighVec (ueCovariance (Cov k))

/-- Definitional unfolding of `multiUESliceMinVec`. -/
theorem multiUESliceMinVec_def [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    multiUESliceMinVec hCov v k =
      (multiUESliceNum_isHermitian hCov v k).minGenRayleighVec (ueCovariance (Cov k)) := by
  rfl

/-- Every `multiUESliceMinVec` update vector has unit Euclidean norm. -/
@[simp]
theorem norm_multiUESliceMinVec [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K)
    (hRk : (ueCovariance (Cov k)).PosDef) :
    ‖multiUESliceMinVec hCov v k‖ = 1 :=
  (multiUESliceNum_isHermitian hCov v k).norm_minGenRayleighVec hRk

/-- Every `multiUESliceMinVec` update vector is nonzero. -/
theorem multiUESliceMinVec_ne_zero [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K)
    (hRk : (ueCovariance (Cov k)).PosDef) :
    multiUESliceMinVec hCov v k ≠ 0 :=
  (multiUESliceNum_isHermitian hCov v k).minGenRayleighVec_ne_zero hRk

/-- Every `multiUESliceMinVec` update vector lies on `Metric.sphere 0 1`. -/
theorem multiUESliceMinVec_mem_sphere [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K)
    (hRk : (ueCovariance (Cov k)).PosDef) :
    multiUESliceMinVec hCov v k ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 :=
  mem_sphere_zero_iff_norm.mpr (norm_multiUESliceMinVec hCov v k hRk)

/-- Generalized eigenvector characterization (`eq:vk_star2`): `multiUESliceMinVec hCov v k` is a
unit eigenvector of `(ueCovariance (Cov k))⁻¹ * multiUESliceNum Cov v k` for its minimum
generalized eigenvalue. -/
theorem multiUESliceMinVec_eigenvector [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K)
    (hRk : (ueCovariance (Cov k)).PosDef) :
    ((ueCovariance (Cov k))⁻¹ * multiUESliceNum Cov v k).toEuclideanLin
        (multiUESliceMinVec hCov v k) =
      ((multiUESliceNum_isHermitian hCov v k).minGenRayleigh (ueCovariance (Cov k)) : ℂ) •
        multiUESliceMinVec hCov v k :=
  (multiUESliceNum_isHermitian hCov v k).toEuclideanLin_inv_mul_minGenRayleighVec hRk

/-- Global optimality of `multiUESliceMinVec` on `{v | v ≠ 0}` for block `k`. -/
theorem isMinOn_nonzero_multiUESliceMinVec [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian) (hR : ∀ j, (ueCovariance (Cov j)).PosDef)
    {v : Fin K → EuclideanSpace ℂ (Fin N)} {k : Fin K} (hv : ∀ j ≠ k, v j ≠ 0) :
    IsMinOn (fun w ↦ multiUEObjective Cov (Function.update v k w))
      {w : EuclideanSpace ℂ (Fin N) | w ≠ 0} (multiUESliceMinVec hCov v k) := by
  have hA := multiUESliceNum_isHermitian hCov v k
  refine isMinOn_iff.mpr fun w hw ↦ ?_
  rw [multiUEObjective_update_eq_rayleigh hCov hR hv,
    multiUEObjective_update_eq_rayleigh hCov hR hv w,
    multiUESliceMinVec_def, hA.euclideanGenRayleigh_minGenRayleighVec (hR k)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hA.minGenRayleigh_le_euclideanGenRayleigh (hR k) hw)
      (by norm_num : (0 : ℝ) ≤ 2)) le_rfl

/-- Global optimality of `multiUESliceMinVec` on `Metric.sphere 0 1` for block `k`. -/
theorem isMinOn_sphere_multiUESliceMinVec [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian) (hR : ∀ j, (ueCovariance (Cov j)).PosDef)
    {v : Fin K → EuclideanSpace ℂ (Fin N)} {k : Fin K} (hv : ∀ j ≠ k, v j ≠ 0) :
    IsMinOn (fun w ↦ multiUEObjective Cov (Function.update v k w))
      (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) (multiUESliceMinVec hCov v k) :=
  (isMinOn_nonzero_multiUESliceMinVec hCov hR hv).of_subset fun _ hw ↦
    ne_zero_of_mem_sphere one_ne_zero ⟨_, hw⟩

/-- Global optimality of `multiUESliceMinVec` on `{v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1}` for block `k`. -/
theorem isMinOn_puncturedBall_multiUESliceMinVec [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian) (hR : ∀ j, (ueCovariance (Cov j)).PosDef)
    {v : Fin K → EuclideanSpace ℂ (Fin N)} {k : Fin K} (hv : ∀ j ≠ k, v j ≠ 0) :
    IsMinOn (fun w ↦ multiUEObjective Cov (Function.update v k w))
      {w : EuclideanSpace ℂ (Fin N) | 0 < ‖w‖ ∧ ‖w‖ ≤ 1} (multiUESliceMinVec hCov v k) :=
  (isMinOn_nonzero_multiUESliceMinVec hCov hR hv).of_subset fun _ hw ↦ norm_pos_iff.mp hw.1

end MultiUESliceAndMinimizer

section Algorithm2AndProposition3

variable {M N K : ℕ}

/-- Single coordinate update of Algorithm 2 (`alg:A2`, exact step size `α = 1`) at block `k`. -/
noncomputable def algA2StepK [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian) (k : Fin K)
    (p : Fin K → EuclideanSpace ℂ (Fin N)) :
    Fin K → EuclideanSpace ℂ (Fin N) :=
  Function.update p k (multiUESliceMinVec hCov p k)

/-- Definitional unfolding of `algA2StepK`. -/
theorem algA2StepK_def [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian) (k : Fin K)
    (p : Fin K → EuclideanSpace ℂ (Fin N)) :
    algA2StepK hCov k p = Function.update p k (multiUESliceMinVec hCov p k) := by
  rfl

/-- Auxiliary `j`-step prefix of a cyclic Algorithm 2 sweep (`α = 1`) over `Fin K`. -/
noncomputable def algA2SweepAux [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian)
    (p : Fin K → EuclideanSpace ℂ (Fin N)) :
    ∀ j : ℕ, j ≤ K → Fin K → EuclideanSpace ℂ (Fin N)
  | 0, _ => p
  | j + 1, hj =>
    algA2StepK hCov ⟨j, Nat.lt_of_succ_le hj⟩
      (algA2SweepAux hCov p j (Nat.le_of_succ_le hj))

/-- Base step (`j = 0`) of `algA2SweepAux`. -/
@[simp]
theorem algA2SweepAux_zero [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian)
    (p : Fin K → EuclideanSpace ℂ (Fin N)) (h0 : 0 ≤ K) :
    algA2SweepAux hCov p 0 h0 = p := by
  rfl

/-- Successor step (`j + 1`) of `algA2SweepAux`. -/
@[simp]
theorem algA2SweepAux_succ [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian)
    (p : Fin K → EuclideanSpace ℂ (Fin N)) (j : ℕ) (hj : j + 1 ≤ K) :
    algA2SweepAux hCov p (j + 1) hj =
      algA2StepK hCov ⟨j, Nat.lt_of_succ_le hj⟩
        (algA2SweepAux hCov p j (Nat.le_of_succ_le hj)) := by
  rfl

/-- Full cyclic sweep of Algorithm 2 (`alg:A2`, `α = 1`) over UEs `k = 0, ..., K - 1`. -/
noncomputable def algA2Sweep [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian)
    (p : Fin K → EuclideanSpace ℂ (Fin N)) :
    Fin K → EuclideanSpace ℂ (Fin N) :=
  algA2SweepAux hCov p K le_rfl

/-- Definitional unfolding of `algA2Sweep`. -/
theorem algA2Sweep_def [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian)
    (p : Fin K → EuclideanSpace ℂ (Fin N)) :
    algA2Sweep hCov p = algA2SweepAux hCov p K le_rfl := by
  rfl

/-- Sequence generated by Algorithm 2 (`alg:A2`) with exact step size `α = 1` starting from
`v₀`. -/
noncomputable def algA2Seq [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian)
    (v₀ : Fin K → EuclideanSpace ℂ (Fin N)) :
    ℕ → Fin K → EuclideanSpace ℂ (Fin N)
  | 0 => v₀
  | n + 1 => algA2Sweep hCov (algA2Seq hCov v₀ n)

/-- Definitional unfolding of `algA2Seq`. -/
theorem algA2Seq_def [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian)
    (v₀ : Fin K → EuclideanSpace ℂ (Fin N)) :
    algA2Seq hCov v₀ = Nat.rec v₀ (fun _ p ↦ algA2Sweep hCov p) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (algA2Sweep hCov) ih

/-- Initial iterate of `algA2Seq`. -/
@[simp]
theorem algA2Seq_zero [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian)
    (v₀ : Fin K → EuclideanSpace ℂ (Fin N)) :
    algA2Seq hCov v₀ 0 = v₀ := by
  rfl

/-- Successor iterate of `algA2Seq`. -/
@[simp]
theorem algA2Seq_succ [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian)
    (v₀ : Fin K → EuclideanSpace ℂ (Fin N)) (n : ℕ) :
    algA2Seq hCov v₀ (n + 1) = algA2Sweep hCov (algA2Seq hCov v₀ n) := by
  rfl

private lemma algA2SweepAux_mem_sphere [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian) (hR : ∀ j, (ueCovariance (Cov j)).PosDef)
    {p : Fin K → EuclideanSpace ℂ (Fin N)}
    (hp : ∀ k, p k ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
    (j : ℕ) (hj : j ≤ K) :
    ∀ k : Fin K, algA2SweepAux hCov p j hj k ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 := by
  induction j with
  | zero => exact hp
  | succ j ih =>
    intro k
    rw [algA2SweepAux_succ, algA2StepK_def]
    by_cases hk : k = ⟨j, Nat.lt_of_succ_le hj⟩
    · subst hk
      simpa only [Function.update_self] using multiUESliceMinVec_mem_sphere hCov _ _ (hR _)
    · simpa only [Function.update_of_ne hk] using ih (Nat.le_of_succ_le hj) k

/-- All iterates of `algA2Seq` remain on `Set.pi Set.univ (fun _ ↦ Metric.sphere 0 1)` whenever
`v₀` does. -/
theorem algA2Seq_mem_sphere [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian) (hR : ∀ j, (ueCovariance (Cov j)).PosDef)
    {v₀ : Fin K → EuclideanSpace ℂ (Fin N)}
    (hv₀ : v₀ ∈ Set.pi Set.univ fun _ : Fin K ↦
      Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) (n : ℕ) :
    algA2Seq hCov v₀ n ∈
      Set.pi Set.univ fun _ : Fin K ↦ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 := by
  rw [Set.mem_univ_pi]
  induction n with
  | zero => exact fun k ↦ Set.mem_univ_pi.mp hv₀ k
  | succ n ih =>
    rw [algA2Seq_succ, algA2Sweep_def]
    exact algA2SweepAux_mem_sphere hCov hR ih K le_rfl

/-- Algorithm 2 (`alg:A2` with `α = 1`) generates a constrained multi-block nonlinear
Gauss--Seidel sequence on `Set.pi Set.univ (fun _ ↦ Metric.sphere 0 1)`. -/
theorem isMultiBlockGSSeq_algA2Seq_sphere [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ j, (Cov j).IsHermitian) (hR : ∀ j, (ueCovariance (Cov j)).PosDef)
    {v₀ : Fin K → EuclideanSpace ℂ (Fin N)}
    (hv₀ : v₀ ∈ Set.pi Set.univ fun _ : Fin K ↦
      Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    PaperLib.Optimization.IsMultiBlockGSSeq (multiUEObjective Cov)
      (fun _ : Fin K ↦ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
      (algA2Seq hCov v₀) := by
  rw [PaperLib.Optimization.isMultiBlockGSSeq_iff]
  refine ⟨fun k ↦ Set.mem_univ_pi.mp hv₀ k, fun n ↦ ?_⟩
  let z : Fin (K + 1) → Fin K → EuclideanSpace ℂ (Fin N) :=
    fun j ↦ algA2SweepAux hCov (algA2Seq hCov v₀ n) j.val (Nat.lt_succ_iff.mp j.isLt)
  refine ⟨z, rfl, rfl, fun k ↦ ?_⟩
  have hcast_mem : ∀ j, z k.castSucc j ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 :=
    algA2SweepAux_mem_sphere hCov hR (Set.mem_univ_pi.mp (algA2Seq_mem_sphere hCov hR hv₀ n))
      k.val (Nat.le_of_lt k.isLt)
  have hcast_nz : ∀ j ≠ k, z k.castSucc j ≠ 0 := fun j _ ↦
    ne_zero_of_mem_sphere one_ne_zero ⟨_, hcast_mem j⟩
  have hz_succ : z k.succ =
      Function.update (z k.castSucc) k (multiUESliceMinVec hCov (z k.castSucc) k) := by
    change algA2SweepAux hCov (algA2Seq hCov v₀ n) (k.val + 1) (Nat.succ_le_of_lt k.isLt) = _
    rw [algA2SweepAux_succ, algA2StepK_def]
    rfl
  have hz_k : z k.succ k = multiUESliceMinVec hCov (z k.castSucc) k := by
    rw [hz_succ, Function.update_self]
  rw [hz_k]
  exact ⟨hz_succ, multiUESliceMinVec_mem_sphere hCov (z k.castSucc) k (hR k),
    isMinOn_sphere_multiUESliceMinVec hCov hR hcast_nz⟩

private noncomputable def rankOneProj (v : EuclideanSpace ℂ (Fin N)) : Fin N × Fin N → ℂ :=
  fun ij ↦ v ij.1 * star (v ij.2)

private lemma continuous_rankOneProj : Continuous (rankOneProj (N := N)) := by
  refine continuous_pi fun ij ↦ ?_
  exact ((EuclideanSpace.proj ij.1).continuous.comp continuous_id).mul
    (continuous_star.comp ((EuclideanSpace.proj ij.2).continuous.comp continuous_id))

private lemma rankOneProj_smul {c : ℂ} (hc : ‖c‖ = 1) (v : EuclideanSpace ℂ (Fin N)) :
    rankOneProj (c • v) = rankOneProj v := by
  ext ij
  simp only [rankOneProj, PiLp.smul_apply, smul_eq_mul]
  have hcc : c * star c = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  calc
    (c * v ij.1) * star (c * v ij.2) = (c * star c) * (v ij.1 * star (v ij.2)) := by
        rw [star_mul']; ring
    _ = v ij.1 * star (v ij.2) := by rw [hcc, one_mul]

private noncomputable def effCovOfProj
    (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (P : Fin N × Fin N → ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun m n ↦ ∑ i : Fin N, ∑ j : Fin N, P (j, i) * Cov (n, i) (m, j)

private lemma effCovOfProj_rankOneProj
    (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    effCovOfProj Cov (rankOneProj v) = effCov Cov v := by
  ext m n
  simp only [effCovOfProj, Matrix.of_apply, rankOneProj, effCov_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_effCovOfProj_entry
    (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (m n : Fin M) :
    Continuous (fun P : Fin N × Fin N → ℂ ↦ effCovOfProj Cov P m n) := by
  simp only [effCovOfProj, Matrix.of_apply]
  exact continuous_sum_finset Finset.univ _ fun i _ ↦
    continuous_sum_finset Finset.univ _ fun j _ ↦
      (continuous_apply (j, i)).mul continuous_const

private noncomputable def multiUEObjectiveProj
    (Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (Q : Fin K → (Fin N × Fin N → ℂ)) : ℝ :=
  ∑ k : Fin K, ∑ j ∈ Finset.univ.erase k,
    (effCovOfProj (Cov k) (Q k) * effCovOfProj (Cov j) (Q j)).trace.re /
      ((effCovOfProj (Cov k) (Q k)).trace.re * (effCovOfProj (Cov j) (Q j)).trace.re)

private lemma multiUEObjectiveProj_rankOneProj
    (Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) :
    multiUEObjectiveProj Cov (fun k ↦ rankOneProj (v k)) = multiUEObjective Cov v := by
  simp only [multiUEObjectiveProj, multiUEObjective_def, spatialCorrelation_def,
    effCovOfProj_rankOneProj]

private lemma effCov_re_trace_pos_multi
    {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hR : (ueCovariance Cov).PosDef) {v : EuclideanSpace ℂ (Fin N)} (hv : v ≠ 0) :
    0 < (effCov Cov v).trace.re := by
  have htr : (effCov Cov v).trace = star v.ofLp ⬝ᵥ ueCovariance Cov *ᵥ v.ofLp :=
    trace_effCov Cov v
  have hv' : v.ofLp ≠ 0 := fun h ↦ hv (PiLp.ext fun i ↦ congrFun h i)
  simpa [htr, RCLike.re_to_complex] using hR.re_dotProduct_pos hv'

private lemma sliceMin_punctured_nonzero_and_fderiv_of_sphere
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hR : ∀ j, (ueCovariance (Cov j)).PosDef)
    {vStar : Fin K → EuclideanSpace ℂ (Fin N)}
    (hvStar : ∀ k : Fin K, vStar k ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
    (hmin_sphere : ∀ k : Fin K,
      IsMinOn (fun w ↦ multiUEObjective Cov (Function.update vStar k w))
        (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) (vStar k)) :
    (∀ k : Fin K,
      IsMinOn (fun w ↦ multiUEObjective Cov (Function.update vStar k w))
        {v : EuclideanSpace ℂ (Fin N) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} (vStar k)) ∧
    (∀ k : Fin K,
      IsMinOn (fun w ↦ multiUEObjective Cov (Function.update vStar k w))
        {v : EuclideanSpace ℂ (Fin N) | v ≠ 0} (vStar k)) ∧
    fderiv ℝ (multiUEObjective Cov) vStar = 0 := by
  have hv_ne : ∀ k : Fin K, vStar k ≠ 0 :=
    fun k ↦ ne_zero_of_mem_sphere one_ne_zero ⟨_, hvStar k⟩
  have hmin_nz : ∀ k : Fin K,
      IsMinOn (fun w ↦ multiUEObjective Cov (Function.update vStar k w))
        {v : EuclideanSpace ℂ (Fin N) | v ≠ 0} (vStar k) := by
    intro k
    refine isMinOn_iff.mpr fun w hw ↦ ?_
    have hc_ne : ((‖w‖ : ℝ) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))
    have hunit : (((‖w‖ : ℝ) : ℂ)⁻¹ • w) ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    rw [← multiUEObjective_update_smul Cov vStar k hc_ne w]
    exact isMinOn_iff.mp (hmin_sphere k) _ hunit
  have hmin_pb : ∀ k : Fin K,
      IsMinOn (fun w ↦ multiUEObjective Cov (Function.update vStar k w))
        {v : EuclideanSpace ℂ (Fin N) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} (vStar k) :=
    fun k ↦ (hmin_nz k).of_subset fun _ hw ↦ norm_pos_iff.mp hw.1
  have hdiff : DifferentiableAt ℝ (multiUEObjective Cov) vStar :=
    differentiableAt_multiUEObjective hR hv_ne
  have hfd_comp : ∀ k : Fin K,
      (fderiv ℝ (multiUEObjective Cov) vStar).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin K ↦ EuclideanSpace ℂ (Fin N)) k) = 0 := by
    intro k
    let Lk : EuclideanSpace ℂ (Fin N) →L[ℝ] (Fin K → EuclideanSpace ℂ (Fin N)) :=
      ContinuousLinearMap.single ℝ (fun _ : Fin K ↦ EuclideanSpace ℂ (Fin N)) k
    have hloc : IsLocalMin (fun w ↦ multiUEObjective Cov (Function.update vStar k w))
        (vStar k) :=
      (hmin_nz k).isLocalMin (isOpen_ne.mem_nhds (hv_ne k))
    have haff : (fun w : EuclideanSpace ℂ (Fin N) ↦ Function.update vStar k w) =
        fun w ↦ Function.update vStar k 0 + Lk w := by
      ext w j
      by_cases hj : j = k
      · subst hj; simp [Lk]
      · simp [Lk, hj]
    have hinj : HasFDerivAt (fun w ↦ Function.update vStar k w) Lk (vStar k) := by
      rw [haff]
      simpa using (hasFDerivAt_const (Function.update vStar k 0) (vStar k)).add Lk.hasFDerivAt
    have hdiff' : HasFDerivAt (multiUEObjective Cov)
        (fderiv ℝ (multiUEObjective Cov) vStar) (Function.update vStar k (vStar k)) := by
      rw [Function.update_eq_self]
      exact hdiff.hasFDerivAt
    have hcomp := hdiff'.comp (vStar k) hinj
    exact hcomp.fderiv.symm.trans hloc.fderiv_eq_zero
  have hfd_zero : fderiv ℝ (multiUEObjective Cov) vStar = 0 := by
    refine ContinuousLinearMap.ext fun h ↦ ?_
    have hsplit : h = ∑ k : Fin K,
        ContinuousLinearMap.single ℝ (fun _ : Fin K ↦ EuclideanSpace ℂ (Fin N)) k (h k) := by
      ext i
      simp
    conv_lhs => rw [hsplit]
    rw [map_sum]
    have hterm : ∀ k : Fin K,
        fderiv ℝ (multiUEObjective Cov) vStar
          (ContinuousLinearMap.single ℝ (fun _ : Fin K ↦ EuclideanSpace ℂ (Fin N)) k (h k)) =
          0 := fun k ↦
      congrArg (fun L : EuclideanSpace ℂ (Fin N) →L[ℝ] ℝ ↦ L (h k)) (hfd_comp k)
    simp_rw [hterm, Finset.sum_const_zero]
    rfl
  exact ⟨hmin_pb, hmin_nz, hfd_zero⟩

private lemma continuousOn_sum_finset {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β) {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Proposition 3 (`prop:prop_gen`)**: For any positive-semidefinite channel covariances
`{Σ_k}_{k=1}^K` with positive-definite UE receive covariances `ueCovariance Σ_k` (`0 < N`) and
initial unit vectors `v₀ ∈ (S^{2N-1})^K`, Algorithm 2 (`alg:A2`) with exact step size `α = 1`
satisfies:
1. Monotone nonincreasing descent of `multiUEObjective` converging to a limit `L ≥ 0`.
2. Existence of at least one cluster point `v* ∈ (S^{2N-1})^K`, with `multiUEObjective` converging
   along the full sequence to `multiUEObjective Cov v*` for every cluster point `v*`.
3. Under Bertsekas's slice uniqueness up to unit-modulus complex phase `c ∈ S¹` (equivalent to
   uniqueness of the rank-one projective matrix `v_k v_kᴴ`), every cluster point `v*` globally
   minimizes each coordinate slice over `Metric.sphere 0 1`, `{v | 0 < ‖v‖ ∧ ‖v‖ ≤ 1}`, and
   `{v | v ≠ 0}`, and has vanishing total real Fréchet derivative
   `fderiv ℝ (multiUEObjective Cov) v* = 0`. -/
theorem prop_multiUE_algA2 [NeZero N]
    {Cov : Fin K → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ k, (Cov k).PosSemidef) (hR : ∀ k, (ueCovariance (Cov k)).PosDef)
    {v₀ : Fin K → EuclideanSpace ℂ (Fin N)}
    (hv₀ : v₀ ∈ Set.pi Set.univ fun _ : Fin K ↦
      Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    let hCovH : ∀ k, (Cov k).IsHermitian := fun k ↦ (hCov k).isHermitian
    Antitone (fun n ↦ multiUEObjective Cov (algA2Seq hCovH v₀ n)) ∧
    (∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun n ↦ multiUEObjective Cov (algA2Seq hCovH v₀ n)) atTop (𝓝 L)) ∧
    (∃ vStar ∈ Set.pi Set.univ (fun _ : Fin K ↦
        Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1),
      MapClusterPt vStar atTop (algA2Seq hCovH v₀)) ∧
    (∀ vStar, MapClusterPt vStar atTop (algA2Seq hCovH v₀) →
      vStar ∈ Set.pi Set.univ (fun _ : Fin K ↦
          Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) ∧
        Tendsto (fun n ↦ multiUEObjective Cov (algA2Seq hCovH v₀ n))
          atTop (𝓝 (multiUEObjective Cov vStar))) ∧
    ((∀ y : Fin K → EuclideanSpace ℂ (Fin N),
        (∀ j, y j ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) → ∀ k : Fin K,
          ∀ v₁ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
          ∀ v₂ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1,
          IsMinOn (fun w ↦ multiUEObjective Cov (Function.update y k w))
            (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) v₁ →
          IsMinOn (fun w ↦ multiUEObjective Cov (Function.update y k w))
            (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) v₂ →
          ∃ c : ℂ, ‖c‖ = 1 ∧ v₁ = c • v₂) →
      ∀ vStar, MapClusterPt vStar atTop (algA2Seq hCovH v₀) →
        (∀ k : Fin K,
          IsMinOn (fun w ↦ multiUEObjective Cov (Function.update vStar k w))
            (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) (vStar k)) ∧
        (∀ k : Fin K,
          IsMinOn (fun w ↦ multiUEObjective Cov (Function.update vStar k w))
            {v : EuclideanSpace ℂ (Fin N) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} (vStar k)) ∧
        (∀ k : Fin K,
          IsMinOn (fun w ↦ multiUEObjective Cov (Function.update vStar k w))
            {v : EuclideanSpace ℂ (Fin N) | v ≠ 0} (vStar k)) ∧
        fderiv ℝ (multiUEObjective Cov) vStar = 0) := by
  intro hCovH
  have hseq := isMultiBlockGSSeq_algA2Seq_sphere hCovH hR hv₀
  have hX_comp : ∀ _ : Fin K, IsCompact (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :=
    fun _ ↦ isCompact_sphere 0 1
  have hX_cl : ∀ _ : Fin K, IsClosed (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :=
    fun _ ↦ Metric.isClosed_sphere
  have hcont := continuousOn_multiUEObjective_sphere hR
  have hbdd : BddBelow (multiUEObjective Cov ''
      Set.pi Set.univ fun _ : Fin K ↦ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :=
    ⟨0, by rintro _ ⟨v, _, rfl⟩; exact multiUEObjective_nonneg hCov v⟩
  obtain ⟨L, hL_tend⟩ := hseq.tendsto_obj_of_bddBelow hbdd
  have hL_nonneg : 0 ≤ L :=
    ge_of_tendsto hL_tend (Eventually.of_forall fun n ↦ multiUEObjective_nonneg hCov _)
  refine ⟨hseq.antitone_obj, ⟨L, hL_nonneg, hL_tend⟩,
    hseq.exists_mapClusterPt_of_isCompact hX_comp,
    fun vStar hcl ↦ hseq.tendsto_obj_of_mapClusterPt hX_cl hcont hcl, fun huniq vStar hcl ↦ ?_⟩
  let S : Set (Fin N × Fin N → ℂ) :=
    rankOneProj '' Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1
  have hS_comp : IsCompact S := (isCompact_sphere 0 1).image continuous_rankOneProj
  have hproj_cont :
      ContinuousOn (multiUEObjectiveProj Cov) (Set.pi Set.univ fun _ : Fin K ↦ S) := by
    change ContinuousOn (fun Q : Fin K → (Fin N × Fin N → ℂ) ↦
        ∑ k : Fin K, ∑ j ∈ Finset.univ.erase k,
          (effCovOfProj (Cov k) (Q k) * effCovOfProj (Cov j) (Q j)).trace.re /
            ((effCovOfProj (Cov k) (Q k)).trace.re *
              (effCovOfProj (Cov j) (Q j)).trace.re))
      (Set.pi Set.univ fun _ : Fin K ↦ S)
    refine continuousOn_sum_finset Finset.univ _ fun k _ ↦
      continuousOn_sum_finset (Finset.univ.erase k) _ fun j _ ↦ ?_
    have hnum_cont : Continuous fun Q : Fin K → (Fin N × Fin N → ℂ) ↦
        (effCovOfProj (Cov k) (Q k) * effCovOfProj (Cov j) (Q j)).trace.re := by
      have hre : (fun Q : Fin K → (Fin N × Fin N → ℂ) ↦
          (effCovOfProj (Cov k) (Q k) * effCovOfProj (Cov j) (Q j)).trace.re) =
          fun Q ↦ (∑ m : Fin M, ∑ l : Fin M,
            effCovOfProj (Cov k) (Q k) m l * effCovOfProj (Cov j) (Q j) l m).re := by
        ext Q
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [hre]
      refine Complex.continuous_re.comp (continuous_sum_finset Finset.univ _ fun m _ ↦
        continuous_sum_finset Finset.univ _ fun l _ ↦ ?_)
      exact ((continuous_effCovOfProj_entry (Cov k) m l).comp (continuous_apply k)).mul
        ((continuous_effCovOfProj_entry (Cov j) l m).comp (continuous_apply j))
    have htr_cont : ∀ r : Fin K, Continuous fun Q : Fin K → (Fin N × Fin N → ℂ) ↦
        (effCovOfProj (Cov r) (Q r)).trace.re := fun r ↦ by
      have hre : (fun Q : Fin K → (Fin N × Fin N → ℂ) ↦
          (effCovOfProj (Cov r) (Q r)).trace.re) =
          fun Q ↦ (∑ m : Fin M, effCovOfProj (Cov r) (Q r) m m).re := by
        ext Q
        simp only [Matrix.trace, Matrix.diag_apply]
      rw [hre]
      exact Complex.continuous_re.comp (continuous_sum_finset Finset.univ _ fun m _ ↦
        (continuous_effCovOfProj_entry (Cov r) m m).comp (continuous_apply r))
    refine hnum_cont.continuousOn.div ((htr_cont k).mul (htr_cont j)).continuousOn fun Q hQ ↦ ?_
    obtain ⟨vk, hvk, hPk⟩ := hQ k trivial
    obtain ⟨vj, hvj, hPj⟩ := hQ j trivial
    rw [← hPk, ← hPj, effCovOfProj_rankOneProj, effCovOfProj_rankOneProj]
    have hpos_k : 0 < (effCov (Cov k) vk).trace.re :=
      effCov_re_trace_pos_multi (hR k) (ne_zero_of_mem_sphere one_ne_zero ⟨_, hvk⟩)
    have hpos_j : 0 < (effCov (Cov j) vj).trace.re :=
      effCov_re_trace_pos_multi (hR j) (ne_zero_of_mem_sphere one_ne_zero ⟨_, hvj⟩)
    exact (mul_pos hpos_k hpos_j).ne'
  let Pseq : ℕ → Fin K → (Fin N × Fin N → ℂ) := fun n k ↦ rankOneProj (algA2Seq hCovH v₀ n k)
  have hPseq_gs :
      PaperLib.Optimization.IsMultiBlockGSSeq (multiUEObjectiveProj Cov) (fun _ ↦ S) Pseq := by
    rw [PaperLib.Optimization.isMultiBlockGSSeq_iff]
    refine ⟨fun k ↦ ⟨algA2Seq hCovH v₀ 0 k, Set.mem_univ_pi.mp hv₀ k, rfl⟩, fun n ↦ ?_⟩
    obtain ⟨z, hz0, hzK, hstep⟩ := (PaperLib.Optimization.isMultiBlockGSSeq_iff.mp hseq).2 n
    let pz : Fin (K + 1) → Fin K → (Fin N × Fin N → ℂ) := fun a k ↦ rankOneProj (z a k)
    refine ⟨pz, ?_, ?_, fun k ↦ ?_⟩
    · ext k ij; simp [pz, Pseq, hz0]
    · ext k ij; simp [pz, Pseq, hzK]
    · obtain ⟨hupd, hk_mem, hk_min⟩ := hstep k
      have hupd_pz : pz k.succ = Function.update (pz k.castSucc) k (pz k.succ k) := by
        ext i ij
        by_cases hi : i = k
        · subst hi; simp [pz]
        · dsimp only [pz]
          rw [Function.update_of_ne hi, hupd, Function.update_of_ne hi]
      have hk_mem_S : pz k.succ k ∈ S := ⟨z k.succ k, hk_mem, rfl⟩
      have hk_min_S :
          IsMinOn (fun W ↦ multiUEObjectiveProj Cov (Function.update (pz k.castSucc) k W))
          S (pz k.succ k) := by
        refine isMinOn_iff.mpr fun W hW ↦ ?_
        obtain ⟨w, hw, rfl⟩ := hW
        have hupd_l : Function.update (pz k.castSucc) k (rankOneProj (z k.succ k)) =
            fun i ↦ rankOneProj (Function.update (z k.castSucc) k (z k.succ k) i) := by
          ext i ij
          by_cases hi : i = k
          · subst hi; simp [pz]
          · simp [pz, Function.update_of_ne hi]
        have hupd_r : Function.update (pz k.castSucc) k (rankOneProj w) =
            fun i ↦ rankOneProj (Function.update (z k.castSucc) k w i) := by
          ext i ij
          by_cases hi : i = k
          · subst hi; simp [pz]
          · simp [pz, Function.update_of_ne hi]
        change multiUEObjectiveProj Cov (Function.update (pz k.castSucc) k
            (rankOneProj (z k.succ k))) ≤
          multiUEObjectiveProj Cov (Function.update (pz k.castSucc) k (rankOneProj w))
        rw [hupd_l, hupd_r, multiUEObjectiveProj_rankOneProj, multiUEObjectiveProj_rankOneProj]
        exact isMinOn_iff.mp hk_min w hw
      exact ⟨hupd_pz, hk_mem_S, hk_min_S⟩
  have hP_uniq : ∀ Y : Fin K → (Fin N × Fin N → ℂ),
      (∀ j, Y j ∈ S) → ∀ k : Fin K, ∀ P₁ ∈ S, ∀ P₂ ∈ S,
      IsMinOn (fun W ↦ multiUEObjectiveProj Cov (Function.update Y k W)) S P₁ →
      IsMinOn (fun W ↦ multiUEObjectiveProj Cov (Function.update Y k W)) S P₂ → P₁ = P₂ := by
    intro Y hY k P₁ hP₁ P₂ hP₂ hmin₁ hmin₂
    choose y hy_mem hy_eq using hY
    obtain ⟨v₁, hv₁, rfl⟩ := hP₁
    obtain ⟨v₂, hv₂, rfl⟩ := hP₂
    have hupd_eq : ∀ w : EuclideanSpace ℂ (Fin N),
        Function.update Y k (rankOneProj w) = fun j ↦ rankOneProj (Function.update y k w j) := by
      intro w
      ext j ij
      by_cases hj : j = k
      · subst hj; simp
      · simp [Function.update_of_ne hj, hy_eq j]
    have hv₁_min : IsMinOn (fun w ↦ multiUEObjective Cov (Function.update y k w))
        (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) v₁ := by
      refine isMinOn_iff.mpr fun w hw ↦ ?_
      have hle := isMinOn_iff.mp hmin₁ (rankOneProj w) ⟨w, hw, rfl⟩
      rwa [hupd_eq v₁, hupd_eq w, multiUEObjectiveProj_rankOneProj,
        multiUEObjectiveProj_rankOneProj] at hle
    have hv₂_min : IsMinOn (fun w ↦ multiUEObjective Cov (Function.update y k w))
        (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) v₂ := by
      refine isMinOn_iff.mpr fun w hw ↦ ?_
      have hle := isMinOn_iff.mp hmin₂ (rankOneProj w) ⟨w, hw, rfl⟩
      rwa [hupd_eq v₂, hupd_eq w, multiUEObjectiveProj_rankOneProj,
        multiUEObjectiveProj_rankOneProj] at hle
    obtain ⟨c, hc, rfl⟩ := huniq y hy_mem k v₁ hv₁ v₂ hv₂ hv₁_min hv₂_min
    exact rankOneProj_smul hc v₂
  have hP_cont_map : Continuous (fun x : Fin K → EuclideanSpace ℂ (Fin N) ↦
      fun k ↦ rankOneProj (x k)) :=
    continuous_pi fun k ↦ continuous_rankOneProj.comp (continuous_apply k)
  have hP_cluster : MapClusterPt (fun k ↦ rankOneProj (vStar k)) atTop Pseq :=
    hcl.map hP_cont_map.continuousAt tendsto_map
  obtain ⟨-, -, hP_min⟩ :=
    hPseq_gs.isMinOn_blocks_of_unique_of_mapClusterPt (fun _ ↦ hS_comp) hproj_cont hP_cluster
      hP_uniq
  have hmin_sphere : ∀ k : Fin K,
      IsMinOn (fun w ↦ multiUEObjective Cov (Function.update vStar k w))
        (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) (vStar k) := by
    intro k
    refine isMinOn_iff.mpr fun w hw ↦ ?_
    have hle := isMinOn_iff.mp (hP_min k) (rankOneProj w) ⟨w, hw, rfl⟩
    have hupd_l : Function.update (fun j ↦ rankOneProj (vStar j)) k (rankOneProj (vStar k)) =
        fun j ↦ rankOneProj (vStar j) := Function.update_eq_self k _
    have hupd_r : Function.update (fun j ↦ rankOneProj (vStar j)) k (rankOneProj w) =
        fun j ↦ rankOneProj (Function.update vStar k w j) := by
      ext j ij
      by_cases hj : j = k
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    rw [hupd_l, hupd_r, multiUEObjectiveProj_rankOneProj, multiUEObjectiveProj_rankOneProj] at hle
    rwa [Function.update_eq_self]
  have hvStar_mem := (hseq.tendsto_obj_of_mapClusterPt hX_cl hcont hcl).1
  obtain ⟨hmin_pb, hmin_nz, hfd_zero⟩ :=
    sliceMin_punctured_nonzero_and_fderiv_of_sphere hR (fun k ↦ hvStar_mem k trivial) hmin_sphere
  exact ⟨hmin_sphere, hmin_pb, hmin_nz, hfd_zero⟩

/-- **Unconditional Proposition 3 for `K = 2`**: when `K = 2`, Bertsekas uniqueness is
unnecessary (Grippo--Sciandrone two-block theorem via
`Optimization.isMultiBlockGSSeq_finTwo_iff_isTwoBlockGSSeq` and
`Optimization.IsTwoBlockGSSeq.isMinOn_blocks_of_mapClusterPt`), so for any Hermitian covariances
`Cov` with positive-definite `ueCovariance (Cov k)` (`0 < N`), coordinatewise global optimality on
the unit sphere, punctured unit ball, and nonzero vectors as well as
`fderiv ℝ (multiUEObjective Cov) v* = 0` hold unconditionally at every cluster point `v*`. -/
theorem prop_multiUE_algA2_finTwo [NeZero N]
    {Cov : Fin 2 → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : ∀ k, (Cov k).IsHermitian) (hR : ∀ k, (ueCovariance (Cov k)).PosDef)
    {v₀ : Fin 2 → EuclideanSpace ℂ (Fin N)}
    (hv₀ : v₀ ∈ Set.pi Set.univ fun _ : Fin 2 ↦
      Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
    {vStar : Fin 2 → EuclideanSpace ℂ (Fin N)}
    (hcl : MapClusterPt vStar atTop (algA2Seq hCov v₀)) :
    vStar ∈ Set.pi Set.univ (fun _ : Fin 2 ↦
        Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) ∧
      Tendsto (fun n ↦ multiUEObjective Cov (algA2Seq hCov v₀ n))
        atTop (𝓝 (multiUEObjective Cov vStar)) ∧
      (∀ k : Fin 2,
        IsMinOn (fun w ↦ multiUEObjective Cov (Function.update vStar k w))
          (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) (vStar k)) ∧
      (∀ k : Fin 2,
        IsMinOn (fun w ↦ multiUEObjective Cov (Function.update vStar k w))
          {v : EuclideanSpace ℂ (Fin N) | 0 < ‖v‖ ∧ ‖v‖ ≤ 1} (vStar k)) ∧
      (∀ k : Fin 2,
        IsMinOn (fun w ↦ multiUEObjective Cov (Function.update vStar k w))
          {v : EuclideanSpace ℂ (Fin N) | v ≠ 0} (vStar k)) ∧
      fderiv ℝ (multiUEObjective Cov) vStar = 0 := by
  have hseq := isMultiBlockGSSeq_algA2Seq_sphere hCov hR hv₀
  have hX_cl : ∀ _ : Fin 2, IsClosed (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :=
    fun _ ↦ Metric.isClosed_sphere
  have hcont := continuousOn_multiUEObjective_sphere hR
  obtain ⟨hvStar_mem, htend⟩ := hseq.tendsto_obj_of_mapClusterPt hX_cl hcont hcl
  have htwo := PaperLib.Optimization.isMultiBlockGSSeq_finTwo_iff_isTwoBlockGSSeq.mp hseq
  have hcont_two :
      ContinuousOn (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N) ↦
        multiUEObjective Cov ![p.1, p.2])
        (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ×ˢ
          Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) := by
    have heq : (fun p : EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N) ↦
        multiUEObjective Cov ![p.1, p.2]) =
        fun p ↦ 2 * twoUEObjective (Cov 0) (Cov 1) p :=
      funext fun p ↦ multiUEObjective_finTwo_eq_two_mul Cov p.1 p.2
    rw [heq]
    exact continuousOn_const.mul (continuousOn_twoUEObjective_sphere (hR 0) (hR 1))
  have hproj_cont :
      Continuous (fun x : Fin 2 → EuclideanSpace ℂ (Fin N) ↦ (x 0, x 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have hcl_two :
      MapClusterPt (vStar 0, vStar 1) atTop
        (fun n ↦ (algA2Seq hCov v₀ n 0, algA2Seq hCov v₀ n 1)) :=
    hcl.map hproj_cont.continuousAt tendsto_map
  obtain ⟨-, -, hmin0, hmin1⟩ :=
    htwo.isMinOn_blocks_of_mapClusterPt Metric.isClosed_sphere Metric.isClosed_sphere hcont_two
      hcl_two
  have hmin_sphere : ∀ k : Fin 2,
      IsMinOn (fun w ↦ multiUEObjective Cov (Function.update vStar k w))
        (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) (vStar k) := by
    intro k
    fin_cases k
    · refine isMinOn_iff.mpr fun w hw ↦ ?_
      have h0 : Function.update vStar 0 (vStar 0) = ![vStar 0, vStar 1] := by
        ext i; fin_cases i <;> rfl
      have hw0 : Function.update vStar 0 w = ![w, vStar 1] := by
        ext i; fin_cases i <;> rfl
      change multiUEObjective Cov (Function.update vStar 0 (vStar 0)) ≤
        multiUEObjective Cov (Function.update vStar 0 w)
      rw [h0, hw0]
      exact isMinOn_iff.mp hmin0 w hw
    · refine isMinOn_iff.mpr fun w hw ↦ ?_
      have h1 : Function.update vStar 1 (vStar 1) = ![vStar 0, vStar 1] := by
        ext i; fin_cases i <;> rfl
      have hw1 : Function.update vStar 1 w = ![vStar 0, w] := by
        ext i; fin_cases i <;> rfl
      change multiUEObjective Cov (Function.update vStar 1 (vStar 1)) ≤
        multiUEObjective Cov (Function.update vStar 1 w)
      rw [h1, hw1]
      exact isMinOn_iff.mp hmin1 w hw
  obtain ⟨hmin_pb, hmin_nz, hfd_zero⟩ :=
    sliceMin_punctured_nonzero_and_fderiv_of_sphere hR (fun k ↦ hvStar_mem k trivial) hmin_sphere
  exact ⟨hvStar_mem, htend, hmin_sphere, hmin_pb, hmin_nz, hfd_zero⟩

end Algorithm2AndProposition3

section DampedCounterexamples

variable {N : ℕ}

/-- Damped update `α v★ + (1 - α) vPrev` from Step `S.3` of Algorithm 2 (`alg:A2`,
`main.tex:442`). -/
noncomputable def algA2DampedUpdate (α : ℝ)
    (vStar vPrev : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  (α : ℂ) • vStar + ((1 - α : ℝ) : ℂ) • vPrev

/-- Definitional unfolding of `algA2DampedUpdate`. -/
theorem algA2DampedUpdate_def (α : ℝ)
    (vStar vPrev : EuclideanSpace ℂ (Fin N)) :
    algA2DampedUpdate α vStar vPrev =
      (α : ℂ) • vStar + ((1 - α : ℝ) : ℂ) • vPrev := by
  rfl

/-- For every `α ∈ (0, 1)` and every pair of distinct unit vectors `u ≠ w`, the unnormalized
damped update `algA2DampedUpdate α u w` satisfies `‖algA2DampedUpdate α u w‖ < 1` and therefore
leaves the feasible sphere `Metric.sphere 0 1` of problem `(P2)`. -/
theorem algA2DampedUpdate_not_mem_sphere {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {u w : EuclideanSpace ℂ (Fin N)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
    (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
    (hne : u ≠ w) :
    ‖algA2DampedUpdate α u w‖ < 1 ∧
      algA2DampedUpdate α u w ∉ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 := by
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hdiff_sq : ‖u - w‖ ^ 2 = 2 - 2 * (⟪u, w⟫_ℂ).re := by
    have hsub := @norm_sub_sq ℂ _ _ _ _ u w
    simp only [RCLike.re_to_complex] at hsub
    rw [hu_norm, hw_norm] at hsub
    linarith
  have hdamp_sq : ‖algA2DampedUpdate α u w‖ ^ 2 = 1 - α * (1 - α) * ‖u - w‖ ^ 2 := by
    rw [algA2DampedUpdate_def]
    have hadd := @norm_add_sq ℂ _ _ _ _ ((α : ℂ) • u) (((1 - α : ℝ) : ℂ) • w)
    simp only [RCLike.re_to_complex] at hadd
    have hnorm_u : ‖(α : ℂ) • u‖ = α := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα.1.le, hu_norm, mul_one]
    have hnorm_w : ‖((1 - α : ℝ) : ℂ) • w‖ = 1 - α := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hα.2.le),
        hw_norm, mul_one]
    have hinner : (⟪(α : ℂ) • u, ((1 - α : ℝ) : ℂ) • w⟫_ℂ).re =
        α * (1 - α) * (⟪u, w⟫_ℂ).re := by
      simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      ring
    have h2re : 2 * (⟪u, w⟫_ℂ).re = 2 - ‖u - w‖ ^ 2 := by linarith [hdiff_sq]
    rw [hnorm_u, hnorm_w, hinner] at hadd
    calc
      ‖(α : ℂ) • u + ((1 - α : ℝ) : ℂ) • w‖ ^ 2
          = α ^ 2 + α * (1 - α) * (2 * (⟪u, w⟫_ℂ).re) + (1 - α) ^ 2 := by rw [hadd]; ring
      _ = α ^ 2 + α * (1 - α) * (2 - ‖u - w‖ ^ 2) + (1 - α) ^ 2 := by rw [h2re]
      _ = 1 - α * (1 - α) * ‖u - w‖ ^ 2 := by ring
  have hdiff_pos : 0 < ‖u - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hlt_sq : ‖algA2DampedUpdate α u w‖ ^ 2 < 1 := by
    rw [hdamp_sq]
    have hprod : 0 < α * (1 - α) * ‖u - w‖ ^ 2 :=
      mul_pos (mul_pos hα.1 (sub_pos.mpr hα.2)) hdiff_pos
    linarith
  have hlt : ‖algA2DampedUpdate α u w‖ < 1 := by
    nlinarith [norm_nonneg (algA2DampedUpdate α u w)]
  exact ⟨hlt, fun hmem ↦ hlt.ne (mem_sphere_zero_iff_norm.mp hmem)⟩

/-- At `α = 1 / 2`, if the chosen generalized eigenvector is negated (`-w`, which is always an
equally valid global minimizer of `eq:P2_2`), `algA2DampedUpdate (1 / 2) (-w) w` collapses to `0`
(the singularity of `multiUEObjective`). -/
theorem algA2Damped_zero_collapse (w : EuclideanSpace ℂ (Fin N)) :
    algA2DampedUpdate (1 / 2) (-w) w = 0 := by
  rw [algA2DampedUpdate_def]
  have h12 : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [h12, smul_neg, neg_add_cancel]

private lemma witness_cov0_posDef :
    let B00 : Matrix (Fin 2) (Fin 2) ℂ := !![(16 : ℂ), -16; -16, 17]
    let B11 : Matrix (Fin 2) (Fin 2) ℂ := !![(48 : ℂ), -42; -42, 39]
    let Cov0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun a b ↦ if a.1 = b.1 then (if a.1 = 0 then B00 a.2 b.2 else B11 a.2 b.2) else 0
    Cov0.PosDef := by
  intro B00 B11 Cov0
  have hherm : Cov0.IsHermitian := by
    ext ⟨m, i⟩ ⟨n, j⟩
    fin_cases m <;> fin_cases n <;> fin_cases i <;> fin_cases j <;>
      simp [Cov0, B00, B11, Matrix.conjTranspose_apply]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hherm, fun x hx ↦ ?_⟩
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = star z * z := fun z ↦ by
    rw [← Complex.ofReal_pow, mul_comm, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hquad : star x ⬝ᵥ Cov0 *ᵥ x =
      ((16 * ‖x (0, 0) - x (0, 1)‖ ^ 2 + ‖x (0, 1)‖ ^ 2 +
        48 * ‖x (1, 0) - (7 / 8 : ℂ) * x (1, 1)‖ ^ 2 + (9 / 4 : ℝ) * ‖x (1, 1)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [hnorm_sq, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Cov0, Matrix.of_apply, B00, B11, Matrix.cons_val_zero, Matrix.cons_val_one, star_sub,
      star_mul']
    norm_num
    ring
  rw [hquad]
  refine Complex.zero_lt_real.mpr ?_
  have hs0 : 0 ≤ ‖x (0, 0) - x (0, 1)‖ ^ 2 := sq_nonneg _
  have hs1 : 0 ≤ ‖x (0, 1)‖ ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ ‖x (1, 0) - (7 / 8 : ℂ) * x (1, 1)‖ ^ 2 := sq_nonneg _
  have hs3 : 0 ≤ ‖x (1, 1)‖ ^ 2 := sq_nonneg _
  by_cases h01 : x (0, 1) = 0
  · by_cases h11 : x (1, 1) = 0
    · have h00_or : x (0, 0) ≠ 0 ∨ x (1, 0) ≠ 0 := by
        by_contra h; push Not at h; apply hx; ext ⟨m, i⟩; fin_cases m <;> fin_cases i <;> tauto
      rcases h00_or with h00 | h10
      · have hp : 0 < ‖x (0, 0) - x (0, 1)‖ ^ 2 := by rw [h01, sub_zero]; positivity
        linarith
      · have hp : 0 < ‖x (1, 0) - (7 / 8 : ℂ) * x (1, 1)‖ ^ 2 := by
          rw [h11, mul_zero, sub_zero]; positivity
        linarith
    · have hp : 0 < ‖x (1, 1)‖ ^ 2 := by positivity
      linarith
  · have hp : 0 < ‖x (0, 1)‖ ^ 2 := by positivity
    linarith

private lemma witness_cov1_posDef :
    let Cov1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun a b ↦ if a.1 = b.1 then
        (if a.1 = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) a.2 b.2
        else ((10 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) a.2 b.2) else 0
    Cov1.PosDef := by
  intro Cov1
  have hherm : Cov1.IsHermitian := by
    ext ⟨m, i⟩ ⟨n, j⟩
    fin_cases m <;> fin_cases n <;> fin_cases i <;> fin_cases j <;>
      simp [Cov1, Matrix.conjTranspose_apply]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hherm, fun x hx ↦ ?_⟩
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = star z * z := fun z ↦ by
    rw [← Complex.ofReal_pow, mul_comm, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hquad : star x ⬝ᵥ Cov1 *ᵥ x =
      ((‖x (0, 0)‖ ^ 2 + ‖x (0, 1)‖ ^ 2 + 10 * ‖x (1, 0)‖ ^ 2 + 10 * ‖x (1, 1)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [hnorm_sq, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Cov1, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    norm_num
    ring
  rw [hquad]
  refine Complex.zero_lt_real.mpr ?_
  have hne : x (0, 0) ≠ 0 ∨ x (0, 1) ≠ 0 ∨ x (1, 0) ≠ 0 ∨ x (1, 1) ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext ⟨m, i⟩; fin_cases m <;> fin_cases i <;> tauto
  have hs0 : 0 ≤ ‖x (0, 0)‖ ^ 2 := sq_nonneg _
  have hs1 : 0 ≤ ‖x (0, 1)‖ ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ ‖x (1, 0)‖ ^ 2 := sq_nonneg _
  have hs3 : 0 ≤ ‖x (1, 1)‖ ^ 2 := sq_nonneg _
  rcases hne with h00 | h01 | h10 | h11
  · have hp : 0 < ‖x (0, 0)‖ ^ 2 := by positivity
    linarith
  · have hp : 0 < ‖x (0, 1)‖ ^ 2 := by positivity
    linarith
  · have hp : 0 < ‖x (1, 0)‖ ^ 2 := by positivity
    linarith
  · have hp : 0 < ‖x (1, 1)‖ ^ 2 := by positivity
    linarith

/-- **Damped Algorithm 2 Strict-Ascent Witness (`N = 2, M = 2, K = 2`)**: for positive-definite
channel covariances `Cov`, initial unit vectors `v₀ 0 = ![1, 0]` and `v₀ 1 = ![1, 0]`, exact
global slice minimizer `vStar = ![(3 / 5 : ℂ), 4 / 5]` (with positive real alignment
`Re ⟪vStar, v₀ 0⟫ = 3 / 5 > 0`), and damping parameter `α = 1 / 2`:
1. `w_damped := algA2DampedUpdate (1 / 2) vStar (v₀ 0) = ![(4 / 5 : ℂ), 2 / 5]` has squared norm
   `4 / 5 < 1` (leaving the feasible sphere of `(P2)`),
2. `multiUEObjective` strictly increases from `31 / 22` at `v₀ 0` to `647 / 440` at `w_damped`, and
3. the same strict increase `31 / 22 < 647 / 440` persists after renormalizing `w_damped` onto
   `Metric.sphere 0 1`. -/
theorem algA2Damped_strict_ascent_witness :
    let B00 : Matrix (Fin 2) (Fin 2) ℂ := !![(16 : ℂ), -16; -16, 17]
    let B11 : Matrix (Fin 2) (Fin 2) ℂ := !![(48 : ℂ), -42; -42, 39]
    let Cov0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun a b ↦ if a.1 = b.1 then (if a.1 = 0 then B00 a.2 b.2 else B11 a.2 b.2) else 0
    let Cov1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun a b ↦ if a.1 = b.1 then
        (if a.1 = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) a.2 b.2
        else ((10 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) a.2 b.2) else 0
    let Cov : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ![Cov0, Cov1]
    let v₀ : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0]]
    let vStar : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℂ), 4 / 5]
    let wDamped := algA2DampedUpdate (1 / 2) vStar (v₀ 0)
    let wNorm : EuclideanSpace ℂ (Fin 2) := ((‖wDamped‖⁻¹ : ℝ) : ℂ) • wDamped
    (∀ k : Fin 2, (Cov k).PosDef) ∧
      (∀ k : Fin 2, v₀ k ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) ∧
      vStar ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ∧
      (⟪vStar, v₀ 0⟫_ℂ).re = 3 / 5 ∧
      0 < (⟪vStar, v₀ 0⟫_ℂ).re ∧
      IsMinOn (fun w ↦ multiUEObjective Cov (Function.update v₀ 0 w))
        (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) vStar ∧
      wDamped = WithLp.toLp 2 ![(4 / 5 : ℂ), 2 / 5] ∧
      ‖wDamped‖ ^ 2 = 4 / 5 ∧
      ‖wDamped‖ < 1 ∧
      wNorm ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ∧
      multiUEObjective Cov (Function.update v₀ 0 (v₀ 0)) = 31 / 22 ∧
      multiUEObjective Cov (Function.update v₀ 0 wDamped) = 647 / 440 ∧
      multiUEObjective Cov (Function.update v₀ 0 wNorm) = 647 / 440 ∧
      multiUEObjective Cov (Function.update v₀ 0 (v₀ 0)) <
        multiUEObjective Cov (Function.update v₀ 0 wDamped) ∧
      multiUEObjective Cov (Function.update v₀ 0 (v₀ 0)) <
        multiUEObjective Cov (Function.update v₀ 0 wNorm) := by
  intro B00 B11 Cov0 Cov1 Cov v₀ vStar wDamped wNorm
  have hCov : ∀ k : Fin 2, (Cov k).PosDef := fun k ↦ by
    fin_cases k
    · exact witness_cov0_posDef
    · exact witness_cov1_posDef
  have hv₀_mem : ∀ k : Fin 2, v₀ k ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    intro k
    have hsq : ‖v₀ k‖ ^ 2 = 1 := by
      fin_cases k <;> simp [v₀, EuclideanSpace.norm_sq_eq]
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (v₀ k)]
  have hvStar_mem : vStar ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖vStar‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [vStar]; norm_num
    nlinarith [norm_nonneg vStar]
  have hinner_re : (⟪vStar, v₀ 0⟫_ℂ).re = 3 / 5 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, vStar, v₀, map_div₀, map_ofNat]
  have hinner_pos : 0 < (⟪vStar, v₀ 0⟫_ℂ).re := by rw [hinner_re]; norm_num
  have heff1 : effCov Cov1 (v₀ 1) 0 0 = 1 ∧ effCov Cov1 (v₀ 1) 0 1 = 0 ∧
      effCov Cov1 (v₀ 1) 1 0 = 0 ∧ effCov Cov1 (v₀ 1) 1 1 = 10 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [effCov_apply, Fin.sum_univ_two, Cov1, v₀]
  have heff0 : ∀ w : EuclideanSpace ℂ (Fin 2),
      effCov Cov0 w 0 0 =
        16 * (star (w 0) * w 0) - 16 * (star (w 0) * w 1) - 16 * (star (w 1) * w 0) +
          17 * (star (w 1) * w 1) ∧
      effCov Cov0 w 0 1 = 0 ∧ effCov Cov0 w 1 0 = 0 ∧
      effCov Cov0 w 1 1 =
        48 * (star (w 0) * w 0) - 42 * (star (w 0) * w 1) - 42 * (star (w 1) * w 0) +
          39 * (star (w 1) * w 1) := by
    intro w
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [effCov_apply, Fin.sum_univ_two, Cov0, Matrix.of_apply, B00]; norm_num; ring
    · simp [effCov_apply, Cov0]
    · simp [effCov_apply, Cov0]
    · simp only [effCov_apply, Fin.sum_univ_two, Cov0, Matrix.of_apply, B11]; norm_num; ring
  have hobj_formula : ∀ w : EuclideanSpace ℂ (Fin 2),
      multiUEObjective Cov (Function.update v₀ 0 w) =
        2 * (((effCov Cov0 w 0 0).re + 10 * (effCov Cov0 w 1 1).re) /
          (((effCov Cov0 w 0 0).re + (effCov Cov0 w 1 1).re) * 11)) := by
    intro w
    have hupd : Function.update v₀ 0 w = ![w, v₀ 1] := by ext i; fin_cases i <;> rfl
    rw [hupd, multiUEObjective_finTwo_eq_two_mul, twoUEObjective_def, spatialCorrelation_def]
    dsimp only [Cov, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    obtain ⟨_, h01, h10, _⟩ := heff0 w
    have htr_prod : (effCov Cov0 w * effCov Cov1 (v₀ 1)).trace.re =
        (effCov Cov0 w 0 0).re + 10 * (effCov Cov0 w 1 1).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, h01, h10,
        heff1.1, heff1.2.1, heff1.2.2.1, heff1.2.2.2, mul_zero, add_zero, zero_add,
        mul_one, Complex.add_re]
      have h10re : (effCov Cov0 w 1 1 * (10 : ℂ)).re = 10 * (effCov Cov0 w 1 1).re := by
        change (_ * ((10 : ℝ) : ℂ)).re = _; rw [mul_comm, Complex.re_ofReal_mul]
      rw [h10re]
    have htr0 : (effCov Cov0 w).trace.re = (effCov Cov0 w 0 0).re + (effCov Cov0 w 1 1).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re]
    have htr1 : (effCov Cov1 (v₀ 1)).trace.re = 11 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, heff1.1, heff1.2.2.2]; norm_num
    rw [htr_prod, htr0, htr1]
  have hnorm_re : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hmin_vStar :
      IsMinOn (fun w ↦ multiUEObjective Cov (Function.update v₀ 0 w))
        (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) vStar := by
    have hvStar_val : multiUEObjective Cov (Function.update v₀ 0 vStar) = 64 / 55 := by
      rw [hobj_formula]
      obtain ⟨h00, _, _, h11⟩ := heff0 vStar
      have h00_val : effCov Cov0 vStar 0 0 = (32 / 25 : ℂ) := by rw [h00]; simp [vStar]; norm_num
      have h11_val : effCov Cov0 vStar 1 1 = (48 / 25 : ℂ) := by rw [h11]; simp [vStar]; norm_num
      rw [h00_val, h11_val]; norm_num
    refine isMinOn_iff.mpr fun w hw ↦ ?_
    rw [hvStar_val, hobj_formula]
    obtain ⟨h00, _, _, h11⟩ := heff0 w
    have hid : 5 * (effCov Cov0 w 0 0 + 10 * effCov Cov0 w 1 1) -
        32 * (effCov Cov0 w 0 0 + effCov Cov0 w 1 1) =
        27 * (star (4 * w 0 - 3 * w 1) * (4 * w 0 - 3 * w 1)) := by
      rw [h00, h11]; simp only [star_sub, star_mul']; norm_num; ring
    have hid_re : 5 * ((effCov Cov0 w 0 0).re + 10 * (effCov Cov0 w 1 1).re) -
        32 * ((effCov Cov0 w 0 0).re + (effCov Cov0 w 1 1).re) =
        27 * ‖4 * w 0 - 3 * w 1‖ ^ 2 := by
      have h := congrArg Complex.re hid
      simp only [Complex.sub_re] at h
      have h5 : (5 * (effCov Cov0 w 0 0 + 10 * effCov Cov0 w 1 1)).re =
          5 * ((effCov Cov0 w 0 0).re + 10 * (effCov Cov0 w 1 1).re) := by
        change (((5 : ℝ) : ℂ) * _).re = _; rw [Complex.re_ofReal_mul]; simp
      have h32 : (32 * (effCov Cov0 w 0 0 + effCov Cov0 w 1 1)).re =
          32 * ((effCov Cov0 w 0 0).re + (effCov Cov0 w 1 1).re) := by
        change (((32 : ℝ) : ℂ) * _).re = _; rw [Complex.re_ofReal_mul]; simp
      have h27 : (27 * (star (4 * w 0 - 3 * w 1) * (4 * w 0 - 3 * w 1))).re =
          27 * ‖4 * w 0 - 3 * w 1‖ ^ 2 := by
        change (((27 : ℝ) : ℂ) * _).re = _; rw [Complex.re_ofReal_mul, hnorm_re]
      linarith
    have htr_pos : 0 < (effCov Cov0 w 0 0).re + (effCov Cov0 w 1 1).re := by
      have hpos := (effCov_posDef (hCov 0) (ne_zero_of_mem_sphere one_ne_zero ⟨_, hw⟩)).re_trace_pos
      simpa only [Cov, Matrix.cons_val_zero, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
        Complex.add_re, RCLike.re_to_complex] using hpos
    have hnum_ge : 32 * ((effCov Cov0 w 0 0).re + (effCov Cov0 w 1 1).re) ≤
        5 * ((effCov Cov0 w 0 0).re + 10 * (effCov Cov0 w 1 1).re) := by
      nlinarith [sq_nonneg ‖4 * w 0 - 3 * w 1‖]
    have hdiv_ge : 32 / 5 ≤ ((effCov Cov0 w 0 0).re + 10 * (effCov Cov0 w 1 1).re) /
        ((effCov Cov0 w 0 0).re + (effCov Cov0 w 1 1).re) :=
      (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) htr_pos).mpr (by linarith)
    calc
      (64 / 55 : ℝ) = 2 * ((32 / 5 : ℝ) / 11) := by norm_num
      _ ≤ 2 * ((((effCov Cov0 w 0 0).re + 10 * (effCov Cov0 w 1 1).re) /
            ((effCov Cov0 w 0 0).re + (effCov Cov0 w 1 1).re)) / 11) := by gcongr
      _ = 2 * (((effCov Cov0 w 0 0).re + 10 * (effCov Cov0 w 1 1).re) /
            (((effCov Cov0 w 0 0).re + (effCov Cov0 w 1 1).re) * 11)) := by rw [div_div]
  have hwDamped_eq : wDamped = WithLp.toLp 2 ![(4 / 5 : ℂ), 2 / 5] := by
    ext i; fin_cases i <;> simp [wDamped, algA2DampedUpdate_def, vStar, v₀] <;> norm_num
  have hwDamped_sq : ‖wDamped‖ ^ 2 = 4 / 5 := by
    rw [hwDamped_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
  have hwDamped_lt : ‖wDamped‖ < 1 := by nlinarith [norm_nonneg wDamped]
  have hwDamped_ne : wDamped ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hwDamped_sq; norm_num at hwDamped_sq
  have hwNorm_mem : wNorm ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwDamped_ne)]
  have hv0_obj : multiUEObjective Cov (Function.update v₀ 0 (v₀ 0)) = 31 / 22 := by
    rw [hobj_formula]; obtain ⟨h00, _, _, h11⟩ := heff0 (v₀ 0)
    have h00_val : effCov Cov0 (v₀ 0) 0 0 = 16 := by rw [h00]; simp [v₀]
    have h11_val : effCov Cov0 (v₀ 0) 1 1 = 48 := by rw [h11]; simp [v₀]
    rw [h00_val, h11_val]; norm_num
  have hwDamped_obj : multiUEObjective Cov (Function.update v₀ 0 wDamped) = 647 / 440 := by
    rw [hobj_formula]; obtain ⟨h00, _, _, h11⟩ := heff0 wDamped
    have h00_val : effCov Cov0 wDamped 0 0 = (68 / 25 : ℂ) := by
      rw [h00, hwDamped_eq]; simp; norm_num
    have h11_val : effCov Cov0 wDamped 1 1 = (252 / 25 : ℂ) := by
      rw [h11, hwDamped_eq]; simp; norm_num
    rw [h00_val, h11_val]; norm_num
  have hc_ne : ((‖wDamped‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hwDamped_ne))
  have hwNorm_obj : multiUEObjective Cov (Function.update v₀ 0 wNorm) = 647 / 440 := by
    change multiUEObjective Cov (Function.update v₀ 0 (((‖wDamped‖⁻¹ : ℝ) : ℂ) • wDamped)) = _
    rw [multiUEObjective_update_smul Cov v₀ 0 hc_ne wDamped, hwDamped_obj]
  have hlt1 : multiUEObjective Cov (Function.update v₀ 0 (v₀ 0)) <
      multiUEObjective Cov (Function.update v₀ 0 wDamped) := by
    rw [hv0_obj, hwDamped_obj]; norm_num
  have hlt2 : multiUEObjective Cov (Function.update v₀ 0 (v₀ 0)) <
      multiUEObjective Cov (Function.update v₀ 0 wNorm) := by
    rw [hv0_obj, hwNorm_obj]; norm_num
  exact ⟨hCov, hv₀_mem, hvStar_mem, hinner_re, hinner_pos, hmin_vStar, hwDamped_eq,
    hwDamped_sq, hwDamped_lt, hwNorm_mem, hv0_obj, hwDamped_obj, hwNorm_obj, hlt1, hlt2⟩

end DampedCounterexamples

end Papers.arxiv_2106_07952

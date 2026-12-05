module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Zhang, Aidin Ferdowsi, Walid Saad,
   "Distributed Generative Adversarial Networks for mmWaveChannel Modeling in Wireless UAV
   Networks", arXiv:2102.10836 (v1), https://arxiv.org/abs/2102.10836. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10836.MultiHopPropagation
public import PaperLib.Combinatorics.Digraph.Metric
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Multi-Hop Sample Coverage Probability, Convergence Time, and A2A Network Optimization

This module formalizes Section III-B (``, Eqs. (7)–(8), ``) of
`arXiv:2102.10836v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
connecting `mixtureDist` to `multiHopWeight`, refuting Theorem 1 (``, Eq. (7)) and
Eq. (8) solvability under the paper's standing hypotheses (see `Papers/arxiv_2102_10836/README.md`,
`## Refuted Key Results` and `## Formalization Notes`), providing an unconditionally valid
repaired coverage probability on `bernoulliProcessMeasure` (`Measure.infinitePi` on `ℕ → Bool`)
whose convergence iteration Eq. (8) exists uniquely for every $p_\tau \in (0, 1)$, and formalizing
the A2A OFDMA communication constraints of optimization problem (9):

1. **Multi-hop mixture expansion and Eq. (7) algebraic structure**:
   - `iteratedMixtureDist` and `iteratedMixtureDist_eq_sum_multiHopWeight`: exact expansion of the
     $t$-step iterated mixture distribution on an $N$-in-regular digraph with equal nonzero dataset
     sizes $s_0 \ne 0$ in terms of `multiHopWeight`;
   - `exists_pair_not_reachable_in_lt_diam`: structural lower bound showing no directed walk
     between a diameter pair $(u, v)$ has length strictly less than `G.diam`;
   - `eq7Formula`: the literal printed right-hand side of Eq. (7) (``);
   - `eq7Formula_eq_one_sub_prod`: pure algebraic telescoping identity equating
     `eq7Formula` to `1 - ∏ j ∈ Finset.Icc l T, (1 - eta ^ l / (1 + N * eta) ^ (j - 1))`.
2. **Case-2 refutations of Theorem 1 (``) and Eq. (8) (`README.md`)**:
   - `fourCycleDigraph` with `fourCycleDigraph_adj`, `isLoopless_fourCycleDigraph`,
     `isStronglyConnected_fourCycleDigraph`, `inDegree_fourCycleDigraph`, and
     `diam_fourCycleDigraph`;
   - `counterexample_eq7Formula_gt_one_twoUAV` ($l = 1, N = 1, \eta = 7/5, T = 1 \implies 7/5 > 1$);
   - `counterexample_eq7Formula_gt_one_fourUAV` ($l = 3, N = 1, \eta = 3 \implies 27/16 > 1$ at
     $T = 3$ and strict decrease at $T = 4$);
   - `eq7Formula_fourUAV_eta_one_lt_half`, `counterexample_eq8_unsolvable_fourUAV`, and
     `counterexample_eq8_unsolvable_fourUAV_nine_tenths` ($l = 3, N = 1, \eta = 1 \implies$
     `eq7Formula 3 1 1 T < 1 / 2` for all $T$, so Eq. (8) has no solution for $p_\tau \ge 1/2$);
   - `theorem_prob_refuted` and `exists_theorem_prob_standing_hypotheses_witness`.
3. **Repaired unconditionally valid coverage probability, Eq. (8), and Problem (9)**:
   - `repairedStepProb` and `repairedCoverageProb` on `bernoulliProcessMeasure`;
   - `repairedCoverageProb_eq_zero_of_lt`, `repairedCoverageProb_eq_one_sub_pow`,
     `repairedCoverageProb_lt_one`, `repairedCoverageProb_lt_succ`, `repairedCoverageProb_mono`,
     `repairedCoverageProb_diam_lt_of_diam_lt`, and `tendsto_repairedCoverageProb_atTop`;
   - `IsConvergenceIteration`, `existsUnique_convergenceIteration`,
     `diam_le_of_isConvergenceIteration`, `isConvergenceIteration_unique`, `convergenceTime`,
     `convergenceTime_le_convergenceTime_iff`, `mul_diam_le_convergenceTime`,
     `convergenceIteration_le_of_diam_le`, `convergenceTime_le_of_diam_le`, and
     `exists_convergenceIteration_witness`;
   - `a2aRate`, `a2aRate_pos_of_snr_pos`, `a2aRate_pos_of_snr_ge`, `outNeighbors`,
     `IsFeasibleA2ANetwork`, and `not_adj_of_snr_lt_threshold`.

## Main declarations

- `Papers.arxiv_2102_10836.iteratedMixtureDist`
- `Papers.arxiv_2102_10836.iteratedMixtureDist_eq_sum_multiHopWeight`
- `Papers.arxiv_2102_10836.eq7Formula`
- `Papers.arxiv_2102_10836.eq7Formula_eq_one_sub_prod`
- `Papers.arxiv_2102_10836.fourCycleDigraph`
- `Papers.arxiv_2102_10836.theorem_prob_refuted`
- `Papers.arxiv_2102_10836.exists_theorem_prob_standing_hypotheses_witness`
- `Papers.arxiv_2102_10836.repairedCoverageProb`
- `Papers.arxiv_2102_10836.repairedCoverageProb_diam_lt_of_diam_lt`
- `Papers.arxiv_2102_10836.tendsto_repairedCoverageProb_atTop`
- `Papers.arxiv_2102_10836.IsConvergenceIteration`
- `Papers.arxiv_2102_10836.existsUnique_convergenceIteration`
- `Papers.arxiv_2102_10836.convergenceTime`
- `Papers.arxiv_2102_10836.convergenceTime_le_of_diam_le`
- `Papers.arxiv_2102_10836.a2aRate`
- `Papers.arxiv_2102_10836.IsFeasibleA2ANetwork`
- `Papers.arxiv_2102_10836.exists_convergenceIteration_witness`

## Source correspondence

- `UAV_channelMap_Distributed_GAN.tex`:
  - Section III-B (lines 313–325): `a2aRate`, `a2aRate_pos_of_snr_pos`, `a2aRate_pos_of_snr_ge`,
    `not_adj_of_snr_lt_threshold`.
  - Section III-B (``, Theorem 1, Eq. (7), lines 333–347): `iteratedMixtureDist`,
    `iteratedMixtureDist_eq_sum_multiHopWeight`, `exists_pair_not_reachable_in_lt_diam`,
    `eq7Formula`, `eq7Formula_eq_one_sub_prod`, `theorem_prob_refuted`,
    `exists_theorem_prob_standing_hypotheses_witness`.
  - Section III-B (Eq. (8) & convergence time, lines 348–358): `repairedCoverageProb`,
    `IsConvergenceIteration`, `existsUnique_convergenceIteration`,
    `diam_le_of_isConvergenceIteration`, `isConvergenceIteration_unique`, `convergenceTime`,
    `convergenceIteration_le_of_diam_le`, `convergenceTime_le_of_diam_le`.
  - Section III-B (``, Problem (9), lines 361–376): `IsFeasibleA2ANetwork`.
  - All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_10836

open Finset Filter MeasureTheory
open scoped Topology

/-! ### Section III-B: Multi-Hop Mixture Expansion and Literal Eq. (7) -/

section MultiHopAndEq7

/-- The `t`-step iterated mixture distribution starting from initial local densities `f` on a
homogeneous UAV network with equal dataset sizes `S = fun _ ↦ s0` and sharing ratio `eta`:
`0 => f` and `t + 1 => mixtureDist G (fun _ ↦ s0) eta f (iteratedMixtureDist G s0 eta f t)`. -/
noncomputable def iteratedMixtureDist {ι Ω : Type*} [Fintype ι]
    (G : Digraph ι) (s0 eta : ℝ) (f : ι → Ω → ℝ) : ℕ → ι → Ω → ℝ
  | 0 => f
  | t + 1 => mixtureDist G (fun _ ↦ s0) eta f (iteratedMixtureDist G s0 eta f t)

/-- Base case (`t = 0`) of `iteratedMixtureDist`. -/
@[simp]
theorem iteratedMixtureDist_zero {ι Ω : Type*} [Fintype ι]
    (G : Digraph ι) (s0 eta : ℝ) (f : ι → Ω → ℝ) :
    iteratedMixtureDist G s0 eta f 0 = f := by
  rw [iteratedMixtureDist]

/-- Recursive step (`t + 1`) of `iteratedMixtureDist`. -/
@[simp]
theorem iteratedMixtureDist_succ {ι Ω : Type*} [Fintype ι]
    (G : Digraph ι) (s0 eta : ℝ) (f : ι → Ω → ℝ) (t : ℕ) :
    iteratedMixtureDist G s0 eta f (t + 1) =
      mixtureDist G (fun _ ↦ s0) eta f (iteratedMixtureDist G s0 eta f t) := by
  rw [iteratedMixtureDist]

/-- Exact multi-hop expansion of `iteratedMixtureDist` on an `N`-in-regular digraph `G` with
equal nonzero dataset sizes `s0 ≠ 0`: after `t` iterations, UAV `v`'s mixture distribution is
`∑ u : ι, multiHopWeight G eta N t u v * f u x`. -/
theorem iteratedMixtureDist_eq_sum_multiHopWeight {ι Ω : Type*} [Fintype ι]
    {G : Digraph ι} {s0 : ℝ} (hs0 : s0 ≠ 0) (eta : ℝ) {N : ℕ}
    (hin : ∀ v : ι, G.inDegree v = N) (f : ι → Ω → ℝ) (t : ℕ) (v : ι) (x : Ω) :
    iteratedMixtureDist G s0 eta f t v x =
      ∑ u : ι, multiHopWeight G eta N t u v * f u x := by
  classical
  induction t generalizing v with
  | zero =>
    rw [iteratedMixtureDist_zero]
    simp only [multiHopWeight_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  | succ t ih =>
    rw [iteratedMixtureDist_succ, mixtureDist_def, localWeight_const G hs0 eta v, hin v,
      mul_comm eta (N : ℝ)]
    have hsum_w :
        ∑ w ∈ inNeighbors G v,
            neighborWeight G (fun _ ↦ s0) eta v w * iteratedMixtureDist G s0 eta f t w x =
          (eta / (1 + (N : ℝ) * eta)) *
            ∑ u : ι, (∑ w ∈ inNeighbors G v, multiHopWeight G eta N t u w) * f u x := by
      calc
        ∑ w ∈ inNeighbors G v,
            neighborWeight G (fun _ ↦ s0) eta v w * iteratedMixtureDist G s0 eta f t w x
            = ∑ w ∈ inNeighbors G v,
                (eta / (1 + (N : ℝ) * eta)) *
                  ∑ u : ι, multiHopWeight G eta N t u w * f u x := by
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [neighborWeight_const G hs0 eta v w, hin v, mul_comm eta (N : ℝ), ih w]
        _ = (eta / (1 + (N : ℝ) * eta)) *
              ∑ w ∈ inNeighbors G v, ∑ u : ι, multiHopWeight G eta N t u w * f u x := by
              rw [← Finset.mul_sum]
        _ = (eta / (1 + (N : ℝ) * eta)) *
              ∑ u : ι, ∑ w ∈ inNeighbors G v, multiHopWeight G eta N t u w * f u x := by
              rw [Finset.sum_comm]
        _ = (eta / (1 + (N : ℝ) * eta)) *
              ∑ u : ι, (∑ w ∈ inNeighbors G v, multiHopWeight G eta N t u w) * f u x := by
              congr 1
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [← Finset.sum_mul]
    have hlocal :
        (1 / (1 + (N : ℝ) * eta)) * f v x =
          ∑ u : ι, (if u = v then 1 / (1 + (N : ℝ) * eta) else 0) * f u x := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hlocal, hsum_w, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [multiHopWeight_succ]
    ring

/-- **Structural lower bound on multi-hop information propagation**:
in any strongly connected finite nonempty UAV network `G : Digraph ι`, there exists a pair of UAVs
`(u, v)` whose shortest directed path length equals `l^{\max} = G.diam`, so no directed walk in
`G` from `u` to `v` can have length strictly less than `G.diam`. -/
theorem exists_pair_not_reachable_in_lt_diam {ι : Type*} [Finite ι] [Nonempty ι] {G : Digraph ι}
    (hSC : G.IsStronglyConnected) :
    ∃ u v : ι, G.dist u v = G.diam ∧
      ∀ p : TauCeti.ArrowWalk G.AdjHom u v, G.diam ≤ p.length := by
  obtain ⟨u, v, huv⟩ := hSC.exists_dist_eq_diam
  refine ⟨u, v, huv, fun p ↦ ?_⟩
  rw [← huv]
  exact hSC.dist_le_length p

/-- The literal printed right-hand side of Eq. (7) (``):
$$\mathbbm{1}_{T \ge l} \frac{\eta^l}{(1 + N\eta)^{l - 1}} +
  \mathbbm{1}_{T > l} \sum_{i = l + 1}^T
    \left[\prod_{j = l}^{i - 1} \left(1 - \frac{\eta^l}{(1 + N\eta)^{j - 1}}\right)\right]
    \frac{\eta^l}{(1 + N\eta)^{i - 1}}.$$ -/
noncomputable def eq7Formula (l : ℕ) (eta : ℝ) (N T : ℕ) : ℝ :=
  (if l ≤ T then eta ^ l / (1 + (N : ℝ) * eta) ^ (l - 1) else 0) +
    (if l < T then
      ∑ i ∈ Finset.Icc (l + 1) T,
        (∏ j ∈ Finset.Ico l i, (1 - eta ^ l / (1 + (N : ℝ) * eta) ^ (j - 1))) *
          (eta ^ l / (1 + (N : ℝ) * eta) ^ (i - 1))
    else 0)

/-- Definitional unfolding of `eq7Formula`. -/
lemma eq7Formula_def (l : ℕ) (eta : ℝ) (N T : ℕ) :
    eq7Formula l eta N T =
      (if l ≤ T then eta ^ l / (1 + (N : ℝ) * eta) ^ (l - 1) else 0) +
        (if l < T then
          ∑ i ∈ Finset.Icc (l + 1) T,
            (∏ j ∈ Finset.Ico l i, (1 - eta ^ l / (1 + (N : ℝ) * eta) ^ (j - 1))) *
              (eta ^ l / (1 + (N : ℝ) * eta) ^ (i - 1))
        else 0) := by
  rfl

/-- Pure algebraic telescoping identity equating the first-success sum on `Finset.Icc l T`
to `1 - ∏ j ∈ Finset.Icc l T, (1 - q j)`. -/
private lemma eq7Formula_eq_one_sub_prod_aux (q : ℕ → ℝ) (l T : ℕ) (hT : l ≤ T) :
    (if l ≤ T then q l else 0) +
      (if l < T then
        ∑ i ∈ Finset.Icc (l + 1) T, (∏ j ∈ Finset.Ico l i, (1 - q j)) * q i
      else 0) =
      1 - ∏ j ∈ Finset.Icc l T, (1 - q j) := by
  induction T with
  | zero =>
    have hl0 : l = 0 := by omega
    subst hl0
    simp
  | succ T ih =>
    rcases eq_or_lt_of_le hT with rfl | hlt
    · simp
    · have hleT : l ≤ T := by omega
      have ih' := ih hleT
      have hIcc1 : Finset.Icc l (T + 1) = insert (T + 1) (Finset.Icc l T) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot1 : T + 1 ∉ Finset.Icc l T := by
        simp only [Finset.mem_Icc]
        omega
      have hIco : Finset.Ico l (T + 1) = Finset.Icc l T := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_Icc]
        omega
      rw [hIcc1, Finset.prod_insert hnot1]
      rcases eq_or_lt_of_le hleT with rfl | hltT
      · have hIcc2 : Finset.Icc (l + 1) (l + 1) = {l + 1} := Finset.Icc_self (l + 1)
        simp only [le_add_iff_nonneg_right, zero_le, ↓reduceIte, lt_add_iff_pos_right,
          Nat.zero_lt_succ, hIcc2, Finset.sum_singleton, hIco, Finset.Icc_self,
          Finset.prod_singleton]
        ring
      · have hleT1 : l ≤ T + 1 := by omega
        have hltT1 : l < T + 1 := by omega
        have hIcc2 :
            Finset.Icc (l + 1) (T + 1) = insert (T + 1) (Finset.Icc (l + 1) T) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot2 : T + 1 ∉ Finset.Icc (l + 1) T := by
          simp only [Finset.mem_Icc]
          omega
        simp only [hleT, ↓reduceIte, hltT] at ih'
        simp only [hleT1, ↓reduceIte, hltT1, hIcc2, Finset.sum_insert hnot2, hIco]
        linear_combination ih'

/-- Pure algebraic telescoping identity for the literal Eq. (7) expression: for all `l ≤ T`,
`eq7Formula l eta N T` equals
`1 - ∏ j ∈ Finset.Icc l T, (1 - eta ^ l / (1 + N * eta) ^ (j - 1))`. -/
theorem eq7Formula_eq_one_sub_prod (l : ℕ) (eta : ℝ) (N T : ℕ) (hT : l ≤ T) :
    eq7Formula l eta N T =
      1 - ∏ j ∈ Finset.Icc l T,
        (1 - eta ^ l / (1 + (N : ℝ) * eta) ^ (j - 1)) := by
  rw [eq7Formula_def]
  exact eq7Formula_eq_one_sub_prod_aux
    (fun j ↦ eta ^ l / (1 + (N : ℝ) * eta) ^ (j - 1)) l T hT

end MultiHopAndEq7

/-! ### Case-2 Refutations of Theorem 1 (``) and Eq. (8) (`README.md`) -/

section Eq7Eq8Refutations

/-- Directed 4-cycle on `Fin 4` with arcs `u → (u + 1) mod 4`. -/
def fourCycleDigraph : Digraph (Fin 4) where
  Adj u v := v.val = (u.val + 1) % 4

/-- Adjacency characterization for `fourCycleDigraph`. -/
@[simp]
theorem fourCycleDigraph_adj (u v : Fin 4) :
    fourCycleDigraph.Adj u v ↔ v.val = (u.val + 1) % 4 :=
  Iff.rfl

/-- `fourCycleDigraph` is loopless. -/
theorem isLoopless_fourCycleDigraph : fourCycleDigraph.IsLoopless := by
  intro u h
  rw [fourCycleDigraph_adj] at h
  omega

/-- Vertex reached after `k` directed steps from `u` in `fourCycleDigraph`. -/
private def fourCycleStep (u : Fin 4) (k : ℕ) : Fin 4 :=
  ⟨(u.val + k) % 4, Nat.mod_lt _ (by omega)⟩

private lemma fourCycleStep_zero (u : Fin 4) : fourCycleStep u 0 = u :=
  Fin.ext (by simp [fourCycleStep, Nat.mod_eq_of_lt u.isLt])

private lemma fourCycleStep_adj (u : Fin 4) (k : ℕ) :
    fourCycleDigraph.Adj (fourCycleStep u k) (fourCycleStep u (k + 1)) := by
  change (u.val + (k + 1)) % 4 = ((u.val + k) % 4 + 1) % 4
  omega

/-- Existence of a directed walk of length `k` from `u` to `fourCycleStep u k`. -/
private lemma exists_fourCycleWalk (u : Fin 4) (k : ℕ) :
    ∃ p : TauCeti.ArrowWalk fourCycleDigraph.AdjHom u (fourCycleStep u k), p.length = k := by
  induction k with
  | zero =>
    rw [fourCycleStep_zero]
    exact ⟨TauCeti.ArrowWalk.nil u, rfl⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨TauCeti.ArrowWalk.cons p ⟨fourCycleStep_adj u k⟩, by simpa using hp⟩

private lemma fourCycleReachable (u : Fin 4) (k : ℕ) :
    Relation.ReflTransGen fourCycleDigraph.Adj u (fourCycleStep u k) := by
  induction k with
  | zero =>
    rw [fourCycleStep_zero]
  | succ k ih =>
    exact Relation.ReflTransGen.tail ih (fourCycleStep_adj u k)

private lemma fourCycleWalk_endpoint {u v : Fin 4}
    (p : TauCeti.ArrowWalk fourCycleDigraph.AdjHom u v) :
    v.val = (u.val + p.length) % 4 := by
  induction p with
  | nil =>
    simp [Nat.mod_eq_of_lt u.isLt]
  | @cons w z q h ih =>
    have hadj : z.val = (w.val + 1) % 4 := h.down
    change z.val = (u.val + (TauCeti.ArrowWalk.length q + 1)) % 4
    omega

/-- `fourCycleDigraph` is strongly connected. -/
theorem isStronglyConnected_fourCycleDigraph : fourCycleDigraph.IsStronglyConnected := by
  intro u v
  let k : ℕ := (v.val + 4 - u.val) % 4
  have hstep : fourCycleStep u k = v := Fin.ext (by simp [fourCycleStep, k]; omega)
  exact hstep ▸ fourCycleReachable u k

/-- Every vertex in `fourCycleDigraph` has in-degree `1`. -/
@[simp]
theorem inDegree_fourCycleDigraph (v : Fin 4) : fourCycleDigraph.inDegree v = 1 := by
  let pred : Fin 4 := ⟨(v.val + 3) % 4, Nat.mod_lt _ (by omega)⟩
  have hset : inNeighbors fourCycleDigraph v = {pred} := by
    ext u
    simp only [mem_inNeighbors_iff, fourCycleDigraph_adj, Finset.mem_singleton, Fin.ext_iff, pred]
    omega
  rw [← card_inNeighbors_eq_inDegree, hset, Finset.card_singleton]

/-- Shortest directed distance from `0` to `3` in `fourCycleDigraph` is `3`. -/
private lemma dist_zero_three_fourCycleDigraph :
    fourCycleDigraph.dist (0 : Fin 4) (3 : Fin 4) = 3 := by
  have hSC := isStronglyConnected_fourCycleDigraph
  have hle : fourCycleDigraph.dist (0 : Fin 4) (3 : Fin 4) ≤ 3 := by
    obtain ⟨p, hp⟩ := exists_fourCycleWalk 0 3
    exact (hSC.dist_le_length (v := fourCycleStep 0 3) p).trans hp.le
  have hge : 3 ≤ fourCycleDigraph.dist (0 : Fin 4) (3 : Fin 4) := by
    obtain ⟨p, _, hp⟩ := hSC.exists_isPath_length_eq_dist (0 : Fin 4) (3 : Fin 4)
    have hend := fourCycleWalk_endpoint p
    rw [hp] at hend
    have h0 : (0 : Fin 4).val = 0 := rfl
    have h3 : (3 : Fin 4).val = 3 := rfl
    rw [h0, h3] at hend
    omega
  exact le_antisymm hle hge

/-- The directed diameter of `fourCycleDigraph` is `3`. -/
@[simp]
theorem diam_fourCycleDigraph : fourCycleDigraph.diam = 3 := by
  have hSC := isStronglyConnected_fourCycleDigraph
  have hdiam_le : fourCycleDigraph.diam ≤ 3 := by
    rw [hSC.diam_le_iff]
    intro u v
    let k : ℕ := (v.val + 4 - u.val) % 4
    have hstep : fourCycleStep u k = v := Fin.ext (by simp [fourCycleStep, k]; omega)
    obtain ⟨p, hp⟩ := hstep ▸ exists_fourCycleWalk u k
    exact (hp ▸ hSC.dist_le_length p).trans (by omega)
  have hdiam_ge : 3 ≤ fourCycleDigraph.diam :=
    dist_zero_three_fourCycleDigraph ▸ hSC.dist_le_diam (0 : Fin 4) (3 : Fin 4)
  exact le_antisymm hdiam_le hdiam_ge

/-- **Counterexample 1 to literal Eq. (7) (2-UAV ring)**: for `l = 1`, `N = 1`, `eta = 7 / 5`,
and `T = 1`, the literal printed Eq. (7) formula evaluates to `7 / 5 > 1`, violating the unit
probability bound. -/
theorem counterexample_eq7Formula_gt_one_twoUAV :
    eq7Formula 1 (7 / 5) 1 1 = 7 / 5 ∧ 1 < eq7Formula 1 (7 / 5) 1 1 := by
  rw [eq7Formula_def]
  norm_num

/-- **Counterexample 2 to literal Eq. (7) (4-UAV ring)**: for `l = 3`, `N = 1`, `eta = 3`,
the literal printed Eq. (7) formula evaluates to `27 / 16 > 1` at `T = 3` and strictly decreases
at `T = 4`, violating both the probability bound `≤ 1` and monotonicity in `T`. -/
theorem counterexample_eq7Formula_gt_one_fourUAV :
    eq7Formula 3 3 1 3 = 27 / 16 ∧ 1 < eq7Formula 3 3 1 3 ∧
      eq7Formula 3 3 1 4 < eq7Formula 3 3 1 3 := by
  have h3 : eq7Formula 3 3 1 3 = 27 / 16 := by
    rw [eq7Formula_def]
    norm_num
  have h4 : eq7Formula 3 3 1 4 = 1431 / 1024 := by
    rw [eq7Formula_def]
    have hIcc : Finset.Icc 4 4 = {4} := Finset.Icc_self 4
    have hIco : Finset.Ico 3 4 = {3} := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceLT, Nat.reduceAdd, hIcc,
      Finset.sum_singleton, hIco, Finset.prod_singleton]
    norm_num
  rw [h3, h4]
  norm_num

/-- Finite union bound: for `a : ℕ → ℝ` taking values in `[0, 1]` on `s`,
`1 - ∏ j ∈ s, (1 - a j) ≤ ∑ j ∈ s, a j`. -/
private lemma one_sub_prod_le_sum (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1) :
    1 - ∏ j ∈ s, (1 - a j) ≤ ∑ j ∈ s, a j := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | insert x s hx ih =>
    have hx_a : 0 ≤ a x ∧ a x ≤ 1 := ha x (Finset.mem_insert_self x s)
    have hs_a : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1 :=
      fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hih := ih hs_a
    have hprod_le : ∏ j ∈ s, (1 - a j) ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj ↦ sub_nonneg.mpr (hs_a j hj).2)
        (fun j hj ↦ sub_le_self 1 (hs_a j hj).1)
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    nlinarith

/-- Geometric sum evaluation:
`∑ j ∈ Finset.Icc 3 (3 + k), (1 / 2 ^ (j - 1)) = 1 / 2 - 1 / 2 ^ (2 + k)`. -/
private lemma sum_inv_two_pow_Icc_three (k : ℕ) :
    ∑ j ∈ Finset.Icc 3 (3 + k), (1 : ℝ) / (2 : ℝ) ^ (j - 1) =
      1 / 2 - 1 / (2 : ℝ) ^ (2 + k) := by
  induction k with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
    norm_num
  | succ k ih =>
    have hIcc : Finset.Icc 3 (3 + (k + 1)) = insert (3 + k + 1) (Finset.Icc 3 (3 + k)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : 3 + k + 1 ∉ Finset.Icc 3 (3 + k) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hexp1 : 3 + k + 1 - 1 = 2 + k + 1 := by omega
    have hexp2 : 2 + (k + 1) = 2 + k + 1 := by omega
    rw [hexp1, hexp2, pow_succ]
    ring

/-- **Strict upper bound on literal Eq. (7) for a 4-UAV ring at `eta = 1, N = 1`**:
for every iteration `T : ℕ`, `eq7Formula 3 1 1 T < 1 / 2`, so literal Eq. (7) never reaches `1 / 2`
even inside the domain `eta ^ l ≤ (1 + N * eta) ^ (l - 1)`. -/
theorem eq7Formula_fourUAV_eta_one_lt_half (T : ℕ) :
    eq7Formula 3 1 1 T < 1 / 2 := by
  by_cases hlt : T < 3
  · rw [eq7Formula_def]
    have hnotle : ¬ (3 ≤ T) := by omega
    have hnotlt : ¬ (3 < T) := by omega
    simp only [hnotle, ↓reduceIte, hnotlt, add_zero]
    norm_num
  · have hle : 3 ≤ T := not_lt.mp hlt
    obtain ⟨k, rfl⟩ : ∃ k, T = 3 + k := Nat.exists_eq_add_of_le hle
    rw [eq7Formula_eq_one_sub_prod 3 1 1 (3 + k) hle]
    have hprod_eq :
        ∏ j ∈ Finset.Icc 3 (3 + k), (1 - (1 : ℝ) ^ 3 / (1 + (1 : ℕ) * (1 : ℝ)) ^ (j - 1)) =
          ∏ j ∈ Finset.Icc 3 (3 + k), (1 - (1 : ℝ) / (2 : ℝ) ^ (j - 1)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      norm_num
    rw [hprod_eq]
    have hunion := one_sub_prod_le_sum (Finset.Icc 3 (3 + k)) (fun j ↦ (1 : ℝ) / (2 : ℝ) ^ (j - 1))
      fun j _ ↦ by
        refine ⟨div_nonneg zero_le_one (pow_nonneg (by norm_num) _), ?_⟩
        rw [div_le_one (pow_pos (by norm_num) _)]
        exact one_le_pow₀ (by norm_num)
    have hsum := sum_inv_two_pow_Icc_three k
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (2 + k) := div_pos one_pos (pow_pos (by norm_num) _)
    linarith

/-- **Counterexample to Eq. (8) solvability with literal Eq. (7) (4-UAV ring)**:
for any confidence level `pTau ≥ 1 / 2`, Eq. (8) with literal `eq7Formula 3 1 1` has no solution
`TG ≥ 1`. -/
theorem counterexample_eq8_unsolvable_fourUAV {pTau : ℝ} (hp : 1 / 2 ≤ pTau) :
    ¬ ∃ TG : ℕ, 1 ≤ TG ∧ eq7Formula 3 1 1 (TG - 1) < pTau ∧
      pTau ≤ eq7Formula 3 1 1 TG := by
  rintro ⟨TG, _, _, hle⟩
  exact absurd (hp.trans hle) (not_le_of_gt (eq7Formula_fourUAV_eta_one_lt_half TG))

/-- Instantiation of `counterexample_eq8_unsolvable_fourUAV` at the paper's target confidence
level `pTau = 9 / 10`. -/
theorem counterexample_eq8_unsolvable_fourUAV_nine_tenths :
    ¬ ∃ TG : ℕ, 1 ≤ TG ∧ eq7Formula 3 1 1 (TG - 1) < (9 / 10 : ℝ) ∧
      (9 / 10 : ℝ) ≤ eq7Formula 3 1 1 TG :=
  counterexample_eq8_unsolvable_fourUAV (by norm_num)

/-- **Case-2 refutation of Theorem 1 (``, Eq. (7))**:
under all standing hypotheses of Section III-B on the 2-UAV complete digraph `G₂ : Digraph (Fin 2)`
(`Adj u v := u ≠ v`, loopless, strongly connected, `1`-in-regular, `G₂.diam = 1`) and the 4-UAV
directed ring `fourCycleDigraph : Digraph (Fin 4)` (`N = 1`, `diam = 3`, equal positive dataset
sizes `S = fun _ ↦ 1000`):
1. At `eta = 7 / 5 > 0`, `1 < eq7Formula G₂.diam (7 / 5) 1 1` and no probability measure `μ` can
   realize `eq7Formula G₂.diam (7 / 5) 1 T` as `(μ (E T)).toReal` for all `T`;
2. At `eta = 3 > 0` on `fourCycleDigraph`, `1 < eq7Formula fourCycleDigraph.diam 3 1 3` and
   `eq7Formula fourCycleDigraph.diam 3 1 4 < eq7Formula fourCycleDigraph.diam 3 1 3`;
3. At `eta = 1 > 0` on `fourCycleDigraph` (inside `eta ^ diam ≤ (1 + N * eta) ^ (diam - 1)`),
   `eq7Formula fourCycleDigraph.diam 1 1 T < 1 / 2` for all `T` and
   `eq7Formula fourCycleDigraph.diam 1 1 3 ≠ multiHopWeight fourCycleDigraph 1 1 3 0 3`. -/
theorem theorem_prob_refuted :
    let G₂ : Digraph (Fin 2) := ⟨fun u v ↦ u ≠ v⟩
    let S₂ : Fin 2 → ℝ := fun _ ↦ 1000
    let S₄ : Fin 4 → ℝ := fun _ ↦ 1000
    G₂.IsLoopless ∧
    G₂.IsStronglyConnected ∧
    (∀ v : Fin 2, G₂.inDegree v = 1) ∧
    G₂.diam = 1 ∧
    (∀ u v : Fin 2, S₂ u = S₂ v ∧ 0 < S₂ u) ∧
    fourCycleDigraph.IsLoopless ∧
    fourCycleDigraph.IsStronglyConnected ∧
    (∀ v : Fin 4, fourCycleDigraph.inDegree v = 1) ∧
    fourCycleDigraph.diam = 3 ∧
    (∀ u v : Fin 4, S₄ u = S₄ v ∧ 0 < S₄ u) ∧
    ((0 : ℝ) < 7 / 5 ∧
      1 < eq7Formula G₂.diam (7 / 5) 1 1 ∧
      ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ) (E : ℕ → Set Ω),
        ∀ T : ℕ, (μ (E T)).toReal = eq7Formula G₂.diam (7 / 5) 1 T) ∧
    ((0 : ℝ) < 3 ∧
      1 < eq7Formula fourCycleDigraph.diam 3 1 3 ∧
      eq7Formula fourCycleDigraph.diam 3 1 4 <
        eq7Formula fourCycleDigraph.diam 3 1 3) ∧
    ((0 : ℝ) < 1 ∧
      (1 : ℝ) ^ fourCycleDigraph.diam ≤
        (1 + (1 : ℕ) * (1 : ℝ)) ^ (fourCycleDigraph.diam - 1) ∧
      (∀ T : ℕ, eq7Formula fourCycleDigraph.diam 1 1 T < 1 / 2) ∧
      eq7Formula fourCycleDigraph.diam 1 1 3 ≠
        multiHopWeight fourCycleDigraph 1 1 3 0 3) := by
  intro G₂ S₂ S₄
  have hG₂loop : G₂.IsLoopless := fun _ h ↦ h rfl
  have hG₂SC : G₂.IsStronglyConnected := by
    intro u v
    rcases eq_or_ne u v with rfl | hne
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hne
  have hG₂deg : ∀ v : Fin 2, G₂.inDegree v = 1 := by
    intro v
    let other : Fin 2 := ⟨1 - v.val, by omega⟩
    have hset : inNeighbors G₂ v = {other} := by
      ext u
      simp only [mem_inNeighbors_iff, Finset.mem_singleton, Fin.ext_iff, other, G₂]
      omega
    rw [← card_inNeighbors_eq_inDegree, hset, Finset.card_singleton]
  have hG₂diam : G₂.diam = 1 := by
    have hle : G₂.diam ≤ 1 := by
      rw [hG₂SC.diam_le_iff]
      intro u v
      rcases eq_or_ne u v with rfl | hne
      · simp [Digraph.dist_self]
      · exact hG₂SC.dist_le_of_adj hne
    have hge : 1 ≤ G₂.diam :=
      (hG₂SC.dist_pos_of_ne (by decide : (0 : Fin 2) ≠ 1)).trans_le (hG₂SC.dist_le_diam 0 1)
    exact le_antisymm hle hge
  refine ⟨hG₂loop, hG₂SC, hG₂deg, hG₂diam, fun _ _ ↦ ⟨rfl, by norm_num⟩,
    isLoopless_fourCycleDigraph, isStronglyConnected_fourCycleDigraph, inDegree_fourCycleDigraph,
    diam_fourCycleDigraph, fun _ _ ↦ ⟨rfl, by norm_num⟩, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, ?_, ?_⟩
    · rw [hG₂diam]
      exact counterexample_eq7Formula_gt_one_twoUAV.2
    · rintro ⟨Ω, _, μ, _, E, hE⟩
      have h1 := hE 1
      rw [hG₂diam, counterexample_eq7Formula_gt_one_twoUAV.1] at h1
      have hprob : (μ (E 1)).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      linarith
  · rw [diam_fourCycleDigraph]
    exact ⟨by norm_num, counterexample_eq7Formula_gt_one_fourUAV.2⟩
  · refine ⟨by norm_num, ?_, ?_, ?_⟩
    · rw [diam_fourCycleDigraph]
      norm_num
    · intro T
      rw [diam_fourCycleDigraph]
      exact eq7Formula_fourUAV_eta_one_lt_half T
    · have hmw : multiHopWeight fourCycleDigraph 1 1 3 0 3 = 1 / 8 := by
        have hpow := multiHopWeight_eq_pow_of_inDegree_eq_one (1 : ℝ)
          isStronglyConnected_fourCycleDigraph inDegree_fourCycleDigraph 0 3
        rw [dist_zero_three_fourCycleDigraph] at hpow
        rw [hpow]
        norm_num
      rw [diam_fourCycleDigraph, hmw, eq7Formula_def]
      norm_num

/-- Non-vacuity witness showing that all standing hypotheses of Section III-B (`Nontrivial`,
`G.IsLoopless`, `G.IsStronglyConnected`, `∀ v, G.inDegree v = N`, `1 ≤ N`, `1 ≤ G.diam`, `0 < s0`,
`0 < eta`) are jointly inhabited on `fourCycleDigraph` with `N = 1`, `s0 = 1000`, `eta = 7 / 5`. -/
theorem exists_theorem_prob_standing_hypotheses_witness :
    ∃ (G : Digraph (Fin 4)) (N : ℕ) (s0 eta : ℝ),
      Nontrivial (Fin 4) ∧
      G.IsLoopless ∧
      G.IsStronglyConnected ∧
      (∀ v : Fin 4, G.inDegree v = N) ∧
      1 ≤ N ∧
      1 ≤ G.diam ∧
      0 < s0 ∧
      0 < eta := by
  refine ⟨fourCycleDigraph, 1, 1000, 7 / 5, inferInstance, isLoopless_fourCycleDigraph,
    isStronglyConnected_fourCycleDigraph, inDegree_fourCycleDigraph, le_rfl, ?_,
    by norm_num, by norm_num⟩
  rw [diam_fourCycleDigraph]
  omega

end Eq7Eq8Refutations

/-! ### Repaired Unconditionally Valid Coverage Probability -/

section RepairedCoverageProbability

variable {ι : Type*}

/-- Stationary per-iteration success probability along a shortest path of length `l = G.diam`:
`0` for `j < l`, and `(eta / (1 + N * eta)) ^ l` for `j ≥ l`. Because `0 < eta / (1 + N * eta) < 1`
for all `eta > 0` and `N ≥ 1`, this value always lies strictly in `(0, 1)`. -/
noncomputable def repairedStepProb (eta : ℝ) (N l j : ℕ) : ℝ :=
  if j < l then 0 else (eta / (1 + (N : ℝ) * eta)) ^ l

/-- Definitional unfolding of `repairedStepProb`. -/
lemma repairedStepProb_def (eta : ℝ) (N l j : ℕ) :
    repairedStepProb eta N l j = if j < l then 0 else (eta / (1 + (N : ℝ) * eta)) ^ l := by
  rfl

/-- Before iteration `l`, `repairedStepProb` vanishes. -/
@[simp]
theorem repairedStepProb_of_lt (eta : ℝ) (N : ℕ) {l j : ℕ} (h : j < l) :
    repairedStepProb eta N l j = 0 := by
  simp [repairedStepProb_def, h]

/-- For `j ≥ l`, `repairedStepProb` equals `(eta / (1 + N * eta)) ^ l`. -/
theorem repairedStepProb_of_le (eta : ℝ) (N : ℕ) {l j : ℕ} (h : l ≤ j) :
    repairedStepProb eta N l j = (eta / (1 + (N : ℝ) * eta)) ^ l := by
  have hnot : ¬ j < l := not_lt.mpr h
  simp [repairedStepProb_def, hnot]

/-- For every `eta > 0`, `N ≥ 1`, `l : ℕ`, and `j : ℕ`, `repairedStepProb eta N l j` lies in
`[0, 1]`. -/
theorem repairedStepProb_mem_Icc {eta : ℝ} {N l : ℕ} (heta : 0 < eta) (hN : 1 ≤ N) (j : ℕ) :
    0 ≤ repairedStepProb eta N l j ∧ repairedStepProb eta N l j ≤ 1 := by
  by_cases hlt : j < l
  · rw [repairedStepProb_of_lt eta N hlt]
    exact ⟨le_rfl, zero_le_one⟩
  · rw [repairedStepProb_of_le eta N (not_lt.mp hlt)]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hden_gt : eta < 1 + (N : ℝ) * eta := by nlinarith
    have hden_pos : 0 < 1 + (N : ℝ) * eta := by linarith
    have hratio_nonneg : 0 ≤ eta / (1 + (N : ℝ) * eta) := div_nonneg heta.le hden_pos.le
    have hratio_le : eta / (1 + (N : ℝ) * eta) ≤ 1 := (div_le_one hden_pos).mpr hden_gt.le
    exact ⟨pow_nonneg hratio_nonneg l, pow_le_one₀ hratio_nonneg hratio_le⟩

/-- Strict upper bound `repairedStepProb eta N l j < 1` for all `eta > 0`, `N ≥ 1`, `l ≥ 1`. -/
theorem repairedStepProb_lt_one {eta : ℝ} {N l : ℕ} (heta : 0 < eta) (hN : 1 ≤ N) (hl : 1 ≤ l)
    (j : ℕ) :
    repairedStepProb eta N l j < 1 := by
  by_cases hlt : j < l
  · rw [repairedStepProb_of_lt eta N hlt]
    exact zero_lt_one
  · rw [repairedStepProb_of_le eta N (not_lt.mp hlt)]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hden_gt : eta < 1 + (N : ℝ) * eta := by nlinarith
    have hden_pos : 0 < 1 + (N : ℝ) * eta := by linarith
    have hratio_nonneg : 0 ≤ eta / (1 + (N : ℝ) * eta) := div_nonneg heta.le hden_pos.le
    have hratio_lt : eta / (1 + (N : ℝ) * eta) < 1 := (div_lt_one hden_pos).mpr hden_gt
    exact pow_lt_one₀ hratio_nonneg hratio_lt (by omega)

/-- The unconditionally valid repaired coverage probability on `bernoulliProcessMeasure`
(`Measure.infinitePi`), replacing the unbounded Eq. (7) step weights with the exact stationary
multi-hop lower bound `(eta / (1 + N * eta)) ^ G.diam` for `j ≥ G.diam`. -/
noncomputable def repairedCoverageProb (G : Digraph ι) (eta : ℝ) (N T : ℕ) : ℝ :=
  coverageEventProb (repairedStepProb eta N G.diam) T

/-- Definitional unfolding of `repairedCoverageProb`. -/
lemma repairedCoverageProb_def (G : Digraph ι) (eta : ℝ) (N T : ℕ) :
    repairedCoverageProb G eta N T = coverageEventProb (repairedStepProb eta N G.diam) T := by
  rfl

/-- Before iteration `G.diam`, `repairedCoverageProb` vanishes. -/
theorem repairedCoverageProb_eq_zero_of_lt (G : Digraph ι) (eta : ℝ) (N : ℕ) {T : ℕ}
    (hT : T < G.diam) :
    repairedCoverageProb G eta N T = 0 := by
  rw [repairedCoverageProb_def]
  refine coverageEventProb_eq_zero_of_forall_zero fun j hj ↦ ?_
  exact repairedStepProb_of_lt eta N ((Finset.mem_Icc.mp hj).2.trans_lt hT)

/-- Closed-form geometric formula for `repairedCoverageProb` when `T ≥ G.diam`:
`repairedCoverageProb G eta N T = 1 - (1 - (eta / (1 + N * eta)) ^ G.diam) ^ (T + 1 - G.diam)`. -/
theorem repairedCoverageProb_eq_one_sub_pow (G : Digraph ι) {eta : ℝ} {N T : ℕ}
    (heta : 0 < eta) (hN : 1 ≤ N) (hdiam : 1 ≤ G.diam) (hT : G.diam ≤ T) :
    repairedCoverageProb G eta N T =
      1 - (1 - (eta / (1 + (N : ℝ) * eta)) ^ G.diam) ^ (T + 1 - G.diam) := by
  set l := G.diam
  have hq : ∀ j ∈ Finset.Icc 1 T,
      0 ≤ repairedStepProb eta N l j ∧ repairedStepProb eta N l j ≤ 1 :=
    fun j _ ↦ repairedStepProb_mem_Icc heta hN j
  rw [repairedCoverageProb_def, coverageEventProb_eq_one_sub_prod hq]
  congr 1
  have hU : Finset.Ico 1 l ∪ Finset.Icc l T = Finset.Icc 1 T := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hD : Disjoint (Finset.Ico 1 l) (Finset.Icc l T) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hj1 hj2
    omega
  have h1 : ∏ j ∈ Finset.Ico 1 l, (1 - repairedStepProb eta N l j) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    rw [repairedStepProb_of_lt eta N (Finset.mem_Ico.mp hj).2, sub_zero]
  rw [← hU, Finset.prod_union hD, h1, one_mul]
  have hconst :
      ∏ j ∈ Finset.Icc l T, (1 - repairedStepProb eta N l j) =
        ∏ _j ∈ Finset.Icc l T, (1 - (eta / (1 + (N : ℝ) * eta)) ^ l) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [repairedStepProb_of_le eta N (Finset.mem_Icc.mp hj).1]
  rw [hconst, Finset.prod_const, Nat.card_Icc]

/-- Monotonicity of `repairedCoverageProb G eta N` across all iterations `T₁ ≤ T₂`. -/
theorem repairedCoverageProb_mono (G : Digraph ι) (eta : ℝ) (N : ℕ) :
    Monotone (repairedCoverageProb G eta N) :=
  coverageEventProb_mono (repairedStepProb eta N G.diam)

/-- Strict upper bound `repairedCoverageProb G eta N T < 1` for all `eta > 0`, `N ≥ 1`,
`G.diam ≥ 1`, and `T : ℕ`. -/
theorem repairedCoverageProb_lt_one (G : Digraph ι) {eta : ℝ} {N : ℕ}
    (heta : 0 < eta) (hN : 1 ≤ N) (hdiam : 1 ≤ G.diam) (T : ℕ) :
    repairedCoverageProb G eta N T < 1 := by
  have hq : ∀ j ∈ Finset.Icc 1 T,
      0 ≤ repairedStepProb eta N G.diam j ∧ repairedStepProb eta N G.diam j ≤ 1 :=
    fun j _ ↦ repairedStepProb_mem_Icc heta hN j
  rw [repairedCoverageProb_def, coverageEventProb_eq_one_sub_prod hq]
  have hprod : 0 < ∏ j ∈ Finset.Icc 1 T, (1 - repairedStepProb eta N G.diam j) :=
    Finset.prod_pos fun j _ ↦ sub_pos.mpr (repairedStepProb_lt_one heta hN hdiam j)
  linarith

/-- Strict monotonicity of `repairedCoverageProb G eta N` from `T` to `T + 1` for
`T ≥ G.diam`. -/
theorem repairedCoverageProb_lt_succ (G : Digraph ι) {eta : ℝ} {N T : ℕ}
    (heta : 0 < eta) (hN : 1 ≤ N) (hdiam : 1 ≤ G.diam) (hT : G.diam ≤ T) :
    repairedCoverageProb G eta N T < repairedCoverageProb G eta N (T + 1) := by
  have hq : ∀ j ∈ Finset.Icc 1 (T + 1),
      0 ≤ repairedStepProb eta N G.diam j ∧ repairedStepProb eta N G.diam j ≤ 1 :=
    fun j _ ↦ repairedStepProb_mem_Icc heta hN j
  have hqT : ∀ j ∈ Finset.Icc 1 T,
      0 ≤ repairedStepProb eta N G.diam j ∧ repairedStepProb eta N G.diam j ≤ 1 :=
    fun j hj ↦ hq j (Finset.Icc_subset_Icc_right (Nat.le_succ T) hj)
  have hIcc : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : T + 1 ∉ Finset.Icc 1 T := by
    simp only [Finset.mem_Icc]
    omega
  rw [repairedCoverageProb_def, repairedCoverageProb_def,
    coverageEventProb_eq_one_sub_prod hqT, coverageEventProb_eq_one_sub_prod hq,
    hIcc, Finset.prod_insert hnot]
  have hprod_pos : 0 < ∏ j ∈ Finset.Icc 1 T, (1 - repairedStepProb eta N G.diam j) :=
    Finset.prod_pos fun j _ ↦ sub_pos.mpr (repairedStepProb_lt_one heta hN hdiam j)
  have hden_pos : 0 < 1 + (N : ℝ) * eta := by
    have : 0 ≤ (N : ℝ) * eta := mul_nonneg (Nat.cast_nonneg N) heta.le
    linarith
  have hstep_pos : 0 < repairedStepProb eta N G.diam (T + 1) := by
    rw [repairedStepProb_of_le eta N (Nat.le_succ_of_le hT)]
    exact pow_pos (div_pos heta hden_pos) G.diam
  nlinarith

/-- **Smaller maximum shortest-path length yields strictly higher coverage probability**:
for `eta > 0`, `1 ≤ N`, `1 ≤ G₁.diam < G₂.diam`, and `G₂.diam ≤ T`,
`repairedCoverageProb G₂ eta N T < repairedCoverageProb G₁ eta N T`. -/
theorem repairedCoverageProb_diam_lt_of_diam_lt {ι₁ ι₂ : Type*}
    {G₁ : Digraph ι₁} {G₂ : Digraph ι₂} {eta : ℝ} {N T : ℕ}
    (heta : 0 < eta) (hN : 1 ≤ N) (hd1 : 1 ≤ G₁.diam) (hlt : G₁.diam < G₂.diam)
    (hT : G₂.diam ≤ T) :
    repairedCoverageProb G₂ eta N T < repairedCoverageProb G₁ eta N T := by
  have hd2 : 1 ≤ G₂.diam := hd1.trans hlt.le
  have hT1 : G₁.diam ≤ T := hlt.le.trans hT
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hden_gt : eta < 1 + (N : ℝ) * eta := by nlinarith
  have hden_pos : 0 < 1 + (N : ℝ) * eta := by linarith
  have hratio_pos : 0 < eta / (1 + (N : ℝ) * eta) := div_pos heta hden_pos
  have hratio_lt : eta / (1 + (N : ℝ) * eta) < 1 := (div_lt_one hden_pos).mpr hden_gt
  set q₁ : ℝ := (eta / (1 + (N : ℝ) * eta)) ^ G₁.diam
  set q₂ : ℝ := (eta / (1 + (N : ℝ) * eta)) ^ G₂.diam
  have hq₂_pos : 0 < q₂ := pow_pos hratio_pos G₂.diam
  have hq₂_lt_q₁ : q₂ < q₁ := pow_lt_pow_right_of_lt_one₀ hratio_pos hratio_lt hlt
  have hq₁_lt_one : q₁ < 1 := pow_lt_one₀ hratio_pos.le hratio_lt (by omega)
  have hr₁_nonneg : 0 ≤ 1 - q₁ := sub_nonneg.mpr hq₁_lt_one.le
  have hr₁_le_one : 1 - q₁ ≤ 1 := sub_le_self 1 (hq₂_pos.trans hq₂_lt_q₁).le
  have hr₁_lt_r₂ : 1 - q₁ < 1 - q₂ := sub_lt_sub_left hq₂_lt_q₁ 1
  have hm_le : T + 1 - G₂.diam ≤ T + 1 - G₁.diam := by omega
  have hm_ne : T + 1 - G₂.diam ≠ 0 := by omega
  have hpow1 : (1 - q₁) ^ (T + 1 - G₁.diam) ≤ (1 - q₁) ^ (T + 1 - G₂.diam) :=
    pow_le_pow_of_le_one hr₁_nonneg hr₁_le_one hm_le
  have hpow2 : (1 - q₁) ^ (T + 1 - G₂.diam) < (1 - q₂) ^ (T + 1 - G₂.diam) :=
    pow_lt_pow_left₀ hr₁_lt_r₂ hr₁_nonneg hm_ne
  rw [repairedCoverageProb_eq_one_sub_pow G₁ heta hN hd1 hT1,
    repairedCoverageProb_eq_one_sub_pow G₂ heta hN hd2 hT]
  linarith

/-- As `T → ∞`, the repaired coverage probability converges to `1` for every `eta > 0`, `N ≥ 1`,
and `G.diam ≥ 1`. -/
theorem tendsto_repairedCoverageProb_atTop (G : Digraph ι) {eta : ℝ} {N : ℕ}
    (heta : 0 < eta) (hN : 1 ≤ N) (hdiam : 1 ≤ G.diam) :
    Tendsto (repairedCoverageProb G eta N) atTop (𝓝 1) := by
  set r : ℝ := 1 - (eta / (1 + (N : ℝ) * eta)) ^ G.diam
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hden_gt : eta < 1 + (N : ℝ) * eta := by nlinarith
  have hden_pos : 0 < 1 + (N : ℝ) * eta := by linarith
  have hq_pos : 0 < (eta / (1 + (N : ℝ) * eta)) ^ G.diam :=
    pow_pos (div_pos heta hden_pos) G.diam
  have hq_le : (eta / (1 + (N : ℝ) * eta)) ^ G.diam ≤ 1 :=
    pow_le_one₀ (div_nonneg heta.le hden_pos.le) ((div_le_one hden_pos).mpr hden_gt.le)
  have hr0 : 0 ≤ r := sub_nonneg.mpr hq_le
  have hr1 : r < 1 := sub_lt_self 1 hq_pos
  have hshift : Tendsto (fun T : ℕ ↦ T + 1 - G.diam) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b + G.diam, fun T hT ↦ by omega⟩
  have hpow : Tendsto (fun T : ℕ ↦ r ^ (T + 1 - G.diam)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp hshift
  have hsub : Tendsto (fun T : ℕ ↦ 1 - r ^ (T + 1 - G.diam)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hpow
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop G.diam] with T hT
  exact (repairedCoverageProb_eq_one_sub_pow G heta hN hdiam hT).symm

end RepairedCoverageProbability

/-! ### Section III-B: Convergence Iteration Eq. (8), Convergence Time, and Problem (9) -/

section ConvergenceTimeAndOptimization

variable {ι : Type*}

/-- A positive integer `TG ≥ 1` is the convergence iteration of network `G : Digraph ι` at
confidence level `pTau ∈ (0, 1)` (Eq. (8), line 350) if
`repairedCoverageProb G eta N (TG - 1) < pTau ≤ repairedCoverageProb G eta N TG`. -/
def IsConvergenceIteration (G : Digraph ι) (eta : ℝ) (N : ℕ) (pTau : ℝ) (TG : ℕ) : Prop :=
  1 ≤ TG ∧ repairedCoverageProb G eta N (TG - 1) < pTau ∧
    pTau ≤ repairedCoverageProb G eta N TG

/-- Definitional unfolding of `IsConvergenceIteration`. -/
lemma isConvergenceIteration_def (G : Digraph ι) (eta : ℝ) (N : ℕ) (pTau : ℝ) (TG : ℕ) :
    IsConvergenceIteration G eta N pTau TG =
      (1 ≤ TG ∧ repairedCoverageProb G eta N (TG - 1) < pTau ∧
        pTau ≤ repairedCoverageProb G eta N TG) := by
  rfl

/-- **Existence and uniqueness of the convergence iteration (Eq. (8))**:
for every `eta > 0`, `N ≥ 1`, `G.diam ≥ 1`, and confidence threshold `pTau ∈ (0, 1)`, there exists
a unique positive integer `TG` satisfying `IsConvergenceIteration G eta N pTau TG`. -/
theorem existsUnique_convergenceIteration (G : Digraph ι) {eta pTau : ℝ} {N : ℕ}
    (heta : 0 < eta) (hN : 1 ≤ N) (hdiam : 1 ≤ G.diam) (hp0 : 0 < pTau) (hp1 : pTau < 1) :
    ∃! TG : ℕ, IsConvergenceIteration G eta N pTau TG := by
  classical
  have hmono : Monotone (repairedCoverageProb G eta N) :=
    repairedCoverageProb_mono G eta N
  have htend := tendsto_repairedCoverageProb_atTop G heta hN hdiam
  have hev : ∀ᶠ T : ℕ in atTop, pTau < repairedCoverageProb G eta N T :=
    (tendsto_order.mp htend).1 pTau hp1
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  have hex : ∃ T : ℕ, pTau ≤ repairedCoverageProb G eta N T := ⟨T₀, (hT₀ T₀ le_rfl).le⟩
  let TG : ℕ := Nat.find hex
  have hTG_ge : pTau ≤ repairedCoverageProb G eta N TG := Nat.find_spec hex
  have hTG_pos : 1 ≤ TG := by
    by_contra h0
    have hTG0 : TG = 0 := by omega
    have hzero : repairedCoverageProb G eta N TG = 0 := by
      rw [hTG0]
      exact repairedCoverageProb_eq_zero_of_lt G eta N (by omega)
    linarith
  have hTG_prev : repairedCoverageProb G eta N (TG - 1) < pTau := by
    have hnot := Nat.find_min hex (m := TG - 1) (by omega)
    exact lt_of_not_ge hnot
  refine ⟨TG, ⟨hTG_pos, hTG_prev, hTG_ge⟩, ?_⟩
  intro T' hT'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : T' ≤ TG - 1 := by omega
    have hprob := hmono hle
    linarith [hT'.2.2, hTG_prev]
  · have hle : TG ≤ T' - 1 := by omega
    have hprob := hmono hle
    linarith [hTG_ge, hT'.2.1]

/-- **Convergence iteration lower bound (Section III-B, line 346)**:
whenever `pTau > 0` and `TG` satisfies Eq. (8), `G.diam ≤ TG`. -/
theorem diam_le_of_isConvergenceIteration {G : Digraph ι} {eta : ℝ} {N : ℕ} {pTau : ℝ} {TG : ℕ}
    (hpTau : 0 < pTau) (hTG : IsConvergenceIteration G eta N pTau TG) :
    G.diam ≤ TG := by
  by_contra hlt
  have hzero := repairedCoverageProb_eq_zero_of_lt G eta N (not_le.mp hlt)
  have hle := hTG.2.2
  linarith

/-- **Uniqueness of the convergence iteration `TG`**:
at most one positive integer `TG` satisfies `IsConvergenceIteration G eta N pTau TG`. -/
theorem isConvergenceIteration_unique {G : Digraph ι} {eta : ℝ} {N : ℕ} {pTau : ℝ}
    {T₁ T₂ : ℕ}
    (h₁ : IsConvergenceIteration G eta N pTau T₁)
    (h₂ : IsConvergenceIteration G eta N pTau T₂) :
    T₁ = T₂ := by
  have hmono : Monotone (repairedCoverageProb G eta N) :=
    repairedCoverageProb_mono G eta N
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : T₁ ≤ T₂ - 1 := by omega
    have hprob := hmono hle
    linarith [h₁.2.2, h₂.2.1]
  · have hle : T₂ ≤ T₁ - 1 := by omega
    have hprob := hmono hle
    linarith [h₂.2.2, h₁.2.1]

/-- The overall convergence time `C(G) = (tTau + tc) * TG` of the distributed GAN learning over
network `G` (Section III-B, line 356). -/
def convergenceTime (tTau tc : ℝ) (TG : ℕ) : ℝ :=
  (tTau + tc) * (TG : ℝ)

/-- Definitional unfolding of `convergenceTime`. -/
lemma convergenceTime_def (tTau tc : ℝ) (TG : ℕ) :
    convergenceTime tTau tc TG = (tTau + tc) * (TG : ℝ) := by
  rfl

/-- For positive iteration duration `tTau + tc > 0`, minimizing `convergenceTime tTau tc TG` is
equivalent to minimizing `TG`. -/
theorem convergenceTime_le_convergenceTime_iff {tTau tc : ℝ} (ht : 0 < tTau + tc)
    {T₁ T₂ : ℕ} :
    convergenceTime tTau tc T₁ ≤ convergenceTime tTau tc T₂ ↔ T₁ ≤ T₂ := by
  rw [convergenceTime_def, convergenceTime_def, mul_le_mul_iff_right₀ ht, Nat.cast_le]

/-- Every convergence iteration `TG` at confidence level `pTau > 0` satisfies the diameter lower
bound `(tTau + tc) * G.diam ≤ convergenceTime tTau tc TG` whenever `0 ≤ tTau + tc`. -/
theorem mul_diam_le_convergenceTime {G : Digraph ι} {eta pTau tTau tc : ℝ} {N TG : ℕ}
    (hpTau : 0 < pTau) (ht : 0 ≤ tTau + tc)
    (hTG : IsConvergenceIteration G eta N pTau TG) :
    (tTau + tc) * (G.diam : ℝ) ≤ convergenceTime tTau tc TG := by
  rw [convergenceTime_def]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (diam_le_of_isConvergenceIteration hpTau hTG)) ht

/-- **Diameter monotonicity of convergence iteration (Section III-B, line 347)**:
if `G₁.diam ≤ G₂.diam` with `1 ≤ G₁.diam`, `eta > 0`, and `1 ≤ N`, then the convergence iteration
`T₁` of `G₁` is at most the convergence iteration `T₂` of `G₂`. -/
theorem convergenceIteration_le_of_diam_le {ι₁ ι₂ : Type*}
    {G₁ : Digraph ι₁} {G₂ : Digraph ι₂} {eta pTau : ℝ} {N T₁ T₂ : ℕ}
    (heta : 0 < eta) (hN : 1 ≤ N) (hd1 : 1 ≤ G₁.diam) (hdiam : G₁.diam ≤ G₂.diam)
    (h₁ : IsConvergenceIteration G₁ eta N pTau T₁)
    (h₂ : IsConvergenceIteration G₂ eta N pTau T₂) :
    T₁ ≤ T₂ := by
  have hpTau : 0 < pTau :=
    lt_of_le_of_lt (coverageEventProb_nonneg _ _) h₁.2.1
  rcases eq_or_lt_of_le hdiam with hEq | hlt
  · have hprob_eq : repairedCoverageProb G₁ eta N = repairedCoverageProb G₂ eta N := by
      funext T
      simp only [repairedCoverageProb_def, hEq]
    have h₁' : IsConvergenceIteration G₂ eta N pTau T₁ := by
      simpa only [IsConvergenceIteration, hprob_eq] using h₁
    exact (isConvergenceIteration_unique h₁' h₂).le
  · have hT₂ : G₂.diam ≤ T₂ := diam_le_of_isConvergenceIteration hpTau h₂
    by_contra hnot
    have hle : T₂ ≤ T₁ - 1 := by omega
    have hlt_prob := repairedCoverageProb_diam_lt_of_diam_lt heta hN hd1 hlt hT₂
    have hmono : repairedCoverageProb G₁ eta N T₂ ≤ repairedCoverageProb G₁ eta N (T₁ - 1) :=
      repairedCoverageProb_mono G₁ eta N hle
    linarith [h₂.2.2, h₁.2.1]

/-- **Diameter monotonicity of overall convergence time (Section III-B, line 347)**:
if `G₁.diam ≤ G₂.diam` with `1 ≤ G₁.diam`, `eta > 0`, `1 ≤ N`, and `0 ≤ tTau + tc`, then
`convergenceTime tTau tc T₁ ≤ convergenceTime tTau tc T₂`. -/
theorem convergenceTime_le_of_diam_le {ι₁ ι₂ : Type*}
    {G₁ : Digraph ι₁} {G₂ : Digraph ι₂} {eta pTau tTau tc : ℝ} {N T₁ T₂ : ℕ}
    (heta : 0 < eta) (hN : 1 ≤ N) (hd1 : 1 ≤ G₁.diam) (ht : 0 ≤ tTau + tc)
    (hdiam : G₁.diam ≤ G₂.diam)
    (h₁ : IsConvergenceIteration G₁ eta N pTau T₁)
    (h₂ : IsConvergenceIteration G₂ eta N pTau T₂) :
    convergenceTime tTau tc T₁ ≤ convergenceTime tTau tc T₂ := by
  rw [convergenceTime_def, convergenceTime_def]
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (convergenceIteration_le_of_diam_le heta hN hd1 hdiam h₁ h₂)) ht

/-- The A2A communication rate `R_{ij} = wb * log₂(1 + Pij * hij / sigmaSq)` from UAV `i` to
UAV `j` over a sub-6 GHz OFDMA resource block of bandwidth `wb` (Section III-B, line 315). -/
noncomputable def a2aRate (wb Pij hij sigmaSq : ℝ) : ℝ :=
  wb * Real.logb 2 (1 + Pij * hij / sigmaSq)

/-- Definitional unfolding of `a2aRate`. -/
lemma a2aRate_def (wb Pij hij sigmaSq : ℝ) :
    a2aRate wb Pij hij sigmaSq = wb * Real.logb 2 (1 + Pij * hij / sigmaSq) := by
  rfl

/-- When `0 < wb` and the received SNR `Pij * hij / sigmaSq` is strictly positive,
`0 < a2aRate wb Pij hij sigmaSq`. -/
theorem a2aRate_pos_of_snr_pos {wb Pij hij sigmaSq : ℝ}
    (hwb : 0 < wb) (hsnr : 0 < Pij * hij / sigmaSq) :
    0 < a2aRate wb Pij hij sigmaSq := by
  rw [a2aRate_def]
  refine mul_pos hwb (Real.logb_pos (by norm_num) ?_)
  linarith

/-- When `0 < wb`, `0 < tau`, and `tau ≤ Pij * hij / sigmaSq`, `0 < a2aRate wb Pij hij sigmaSq`. -/
theorem a2aRate_pos_of_snr_ge {wb Pij hij sigmaSq : ℝ} (tau : ℝ)
    (hwb : 0 < wb) (htau : 0 < tau) (hsnr : tau ≤ Pij * hij / sigmaSq) :
    0 < a2aRate wb Pij hij sigmaSq :=
  a2aRate_pos_of_snr_pos hwb (lt_of_lt_of_le htau hsnr)

/-- The finite set of out-neighbors to whom UAV `i` transmits generated channel samples in the
directed communication network `G : Digraph ι`. -/
noncomputable def outNeighbors [Fintype ι] (G : Digraph ι) (i : ι) : Finset ι := by
  classical exact Finset.univ.filter fun j ↦ G.Adj i j

/-- Membership in `outNeighbors G i` is directed adjacency `G.Adj i j`. -/
@[simp, grind =]
theorem mem_outNeighbors_iff [Fintype ι] {G : Digraph ι} {i j : ι} :
    j ∈ outNeighbors G i ↔ G.Adj i j := by
  classical simp [outNeighbors]

/-- The cardinality of `outNeighbors G i` equals the canonical out-degree `G.outDegree i`. -/
@[simp]
theorem card_outNeighbors_eq_outDegree [Fintype ι] (G : Digraph ι) (i : ι) :
    #(outNeighbors G i) = G.outDegree i := by
  classical rw [outNeighbors, G.outDegree_eq_card_filter]

/-- The feasible set of A2A communication networks `G : Digraph ι` satisfying all constraints
(\ref{consPower})–(\ref{consEdge}) of centralized optimization problem (9) (``,
lines 362–372), with explicit denominator-positivity guards `0 < sigmaSq` and
`0 < a2aRate wb (P i j) (h i j) sigmaSq` ruling out division-by-zero totalizations. -/
def IsFeasibleA2ANetwork [Fintype ι] (G : Digraph ι)
    (P h : ι → ι → ℝ) (S : ι → ℝ)
    (Pmax sigmaSq tau eta wb tTau : ℝ) : Prop :=
  G.IsLoopless ∧
  0 < sigmaSq ∧
  (∀ i : ι, (∑ j ∈ outNeighbors G i, P i j) ≤ Pmax) ∧
  (∀ i j : ι, G.Adj i j → tau ≤ P i j * h i j / sigmaSq) ∧
  (∀ i j : ι, G.Adj i j →
    0 < a2aRate wb (P i j) (h i j) sigmaSq ∧
    eta * S i / a2aRate wb (P i j) (h i j) sigmaSq ≤ tTau) ∧
  G.IsStronglyConnected ∧
  G.arcCount ≤ Fintype.card ι

/-- Definitional unfolding of `IsFeasibleA2ANetwork`. -/
lemma isFeasibleA2ANetwork_def [Fintype ι] (G : Digraph ι)
    (P h : ι → ι → ℝ) (S : ι → ℝ)
    (Pmax sigmaSq tau eta wb tTau : ℝ) :
    IsFeasibleA2ANetwork G P h S Pmax sigmaSq tau eta wb tTau =
      (G.IsLoopless ∧
        0 < sigmaSq ∧
        (∀ i : ι, (∑ j ∈ outNeighbors G i, P i j) ≤ Pmax) ∧
        (∀ i j : ι, G.Adj i j → tau ≤ P i j * h i j / sigmaSq) ∧
        (∀ i j : ι, G.Adj i j →
          0 < a2aRate wb (P i j) (h i j) sigmaSq ∧
          eta * S i / a2aRate wb (P i j) (h i j) sigmaSq ≤ tTau) ∧
        G.IsStronglyConnected ∧
        G.arcCount ≤ Fintype.card ι) := by
  rfl

/-- **SNR threshold exclusion rule (Section III-B, line 318)**:
in any feasible A2A communication network, if `P i j * h i j / sigmaSq < tau`, then
`¬ G.Adj i j`. -/
theorem not_adj_of_snr_lt_threshold [Fintype ι] {G : Digraph ι}
    {P h : ι → ι → ℝ} {S : ι → ℝ} {Pmax sigmaSq tau eta wb tTau : ℝ}
    (hfeas : IsFeasibleA2ANetwork G P h S Pmax sigmaSq tau eta wb tTau)
    {i j : ι} (hsnr : P i j * h i j / sigmaSq < tau) :
    ¬ G.Adj i j := fun hadj ↦
  not_le_of_gt hsnr (hfeas.2.2.2.1 i j hadj)

/-- Concrete non-vacuity witness jointly inhabiting `IsConvergenceIteration` on
`fourCycleDigraph` with `G.IsStronglyConnected`, `G.diam = 3`, `eta = 1`, `N = 1`, `pTau = 1 / 2`,
and `TG = 8` (`repairedCoverageProb fourCycleDigraph 1 1 7 = 15961 / 32768 < 1 / 2` and
`1 / 2 ≤ 144495 / 262144 = repairedCoverageProb fourCycleDigraph 1 1 8`). -/
theorem exists_convergenceIteration_witness :
    ∃ (G : Digraph (Fin 4)),
      G.IsStronglyConnected ∧
      G.diam = 3 ∧
      IsConvergenceIteration G 1 1 (1 / 2) 8 := by
  refine ⟨fourCycleDigraph, isStronglyConnected_fourCycleDigraph, diam_fourCycleDigraph, ?_⟩
  rw [isConvergenceIteration_def]
  have h7 : repairedCoverageProb fourCycleDigraph 1 1 7 = 1 - (7 / 8 : ℝ) ^ 5 := by
    rw [repairedCoverageProb_eq_one_sub_pow fourCycleDigraph one_pos le_rfl
      (by rw [diam_fourCycleDigraph]; omega) (by rw [diam_fourCycleDigraph]; omega),
      diam_fourCycleDigraph]
    norm_num
  have h8 : repairedCoverageProb fourCycleDigraph 1 1 8 = 1 - (7 / 8 : ℝ) ^ 6 := by
    rw [repairedCoverageProb_eq_one_sub_pow fourCycleDigraph one_pos le_rfl
      (by rw [diam_fourCycleDigraph]; omega) (by rw [diam_fourCycleDigraph]; omega),
      diam_fourCycleDigraph]
    norm_num
  refine ⟨by omega, ?_, ?_⟩
  · rw [show (8 - 1 : ℕ) = 7 by rfl, h7]
    norm_num
  · rw [h8]
    norm_num

end ConvergenceTimeAndOptimization

end Papers.arxiv_2102_10836

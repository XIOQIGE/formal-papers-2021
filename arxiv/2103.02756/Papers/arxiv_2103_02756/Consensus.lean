module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "Probability of Consensus of
   Hegselmann-Krause Dynamics", arXiv:2103.02756, https://arxiv.org/abs/2103.02756. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02756.ConnectedPreserving

/-!
# Consensus Convergence for Synchronous Hegselmann-Krause Trajectories

Proves consensus convergence (`IsConsensus`) for `ε`-trivial initial profiles, ball-confined
profiles, trajectories whose interaction graphs remain connected for all time steps (in arbitrary
real inner product spaces, via a self-contained quadratic Lyapunov function under standard Lean
axioms), and connected initial profiles with `n ≤ 4` agents.

## Main declarations

- `Papers.arxiv_2103_02756.hkStep_eq_of_isEpsTrivial`,
  `Papers.arxiv_2103_02756.isConsensus_of_isEpsTrivial`: consensus in one step for
  `ε`-trivial profiles (`main.tex:68`).
- `Papers.arxiv_2103_02756.isConsensus_of_closedBall_subset`,
  `Papers.arxiv_2103_02756.isConsensus_of_ball_subset`: consensus when all initial opinions lie
  in a ball of radius `ε / 2` (`pT1` / `pCo1`).
- `Papers.arxiv_2103_02756.isConsensus_of_forall_connected`: quadratic Lyapunov consensus from
  persistent connectivity in `[InnerProductSpace ℝ E]`.
- `Papers.arxiv_2103_02756.isConsensus_of_connected_le_four`: consensus from initial
  connectivity for `n ≤ 4` (`main.tex:140, 267`).
- `Papers.arxiv_2103_02756.pL4_nonvacuity_fin_four`: intended-domain non-vacuity witness.

## Source correspondence

- `main.tex`, Section 1 (L68) and Section 3 (L140, L267).

## Formalization notes

None.
-/

public section

noncomputable section

open Finset Filter Metric
open scoped InnerProductSpace

namespace Papers.arxiv_2103_02756

section EpsTrivialConsensus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `main.tex:68`: if `x` is `ε`-trivial, then `hkStep ε x` is constant across all
agents, so consensus is reached in one step. -/
theorem hkStep_eq_of_isEpsTrivial {n : ℕ} {ε : ℝ} {x : Fin n → E}
    (htriv : IsEpsTrivial ε x) (i j : Fin n) : hkStep ε x i = hkStep ε x j := by
  have hnb : ∀ k : Fin n, hkNeighbors ε x k = Finset.univ := by
    intro k
    ext m
    simp [mem_hkNeighbors_iff, (isEpsTrivial_iff ε x).mp htriv m k]
  rw [hkStep_apply, hkStep_apply, hnb i, hnb j]

/-- `main.tex:68`: if the initial profile `x₀` is `ε`-trivial (`0 ≤ ε`), then the trajectory
is constant across all agents for every `t ≥ 1` and reaches consensus. -/
theorem isConsensus_of_isEpsTrivial {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {x₀ : Fin n → E}
    (htriv : IsEpsTrivial ε x₀) : IsConsensus ε x₀ := by
  have hconst : ∀ t : ℕ, ∀ i j : Fin n,
      hkTrajectory ε x₀ (t + 1) i = hkTrajectory ε x₀ (t + 1) j := by
    intro t
    induction t with
    | zero =>
      intro i j
      rw [hkTrajectory_succ, hkTrajectory_zero, hkStep_eq_of_isEpsTrivial htriv i j]
    | succ t ih =>
      intro i j
      have htriv_t : IsEpsTrivial ε (hkTrajectory ε x₀ (t + 1)) :=
        (isEpsTrivial_iff ε _).mpr fun a b ↦ by rw [ih a b, dist_self]; exact hε
      rw [hkTrajectory_succ]
      exact hkStep_eq_of_isEpsTrivial htriv_t i j
  have hdiam : ∀ t : ℕ, hkDiameter (hkTrajectory ε x₀ (t + 1)) = 0 := fun t ↦
    le_antisymm (hkDiameter_le le_rfl fun i j ↦ by rw [hconst t i j, dist_self])
      (hkDiameter_nonneg _)
  rw [isConsensus_iff]
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun t ht ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact hdiam k

/-- If every initial opinion lies in `Metric.closedBall z (ε / 2)` (`0 ≤ ε`), then `x₀` is
`ε`-trivial and therefore reaches consensus. -/
theorem isConsensus_of_closedBall_subset {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {x₀ : Fin n → E}
    {z : E} (hz : ∀ i : Fin n, x₀ i ∈ Metric.closedBall z (ε / 2)) : IsConsensus ε x₀ := by
  refine isConsensus_of_isEpsTrivial hε ((isEpsTrivial_iff ε x₀).mpr fun i j ↦ ?_)
  have hi : dist (x₀ i) z ≤ ε / 2 := mem_closedBall.mp (hz i)
  have hj : dist z (x₀ j) ≤ ε / 2 := by rw [dist_comm]; exact mem_closedBall.mp (hz j)
  linarith [dist_triangle (x₀ i) z (x₀ j)]

/-- If every initial opinion lies in `Metric.ball z (ε / 2)` (`0 < ε`), then `x₀` reaches
consensus. -/
theorem isConsensus_of_ball_subset {n : ℕ} {ε : ℝ} (hε : 0 < ε) {x₀ : Fin n → E}
    {z : E} (hz : ∀ i : Fin n, x₀ i ∈ Metric.ball z (ε / 2)) : IsConsensus ε x₀ :=
  isConsensus_of_closedBall_subset hε.le fun i ↦ Metric.ball_subset_closedBall (hz i)

end EpsTrivialConsensus

section LyapunovConsensus

/-- Quadratic Lyapunov function `V(x) = (1 / 2) * ∑ i j, min ‖x i - x j‖^2 ε^2`. -/
private def lyapV {E : Type*} [NormedAddCommGroup E] {n : ℕ} (ε : ℝ) (x : Fin n → E) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, min (‖x i - x j‖ ^ 2) (ε ^ 2)

private theorem lyapV_nonneg {E : Type*} [NormedAddCommGroup E] {n : ℕ} (ε : ℝ)
    (x : Fin n → E) : 0 ≤ lyapV ε x := by
  dsimp [lyapV]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact le_min (sq_nonneg _) (sq_nonneg _)

/-- Symmetry of summing over confidence neighborhoods:
`∑ i, ∑ j ∈ N_i, g i j = ∑ i, ∑ j ∈ N_i, g j i`. -/
private theorem sum_hkNeighbors_symm {E : Type*} [NormedAddCommGroup E] {n : ℕ} (ε : ℝ)
    (x : Fin n → E) (g : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, g i j) =
      ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, g j i := by
  classical
  have hL : (∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, g i j) =
      ∑ i : Fin n, ∑ j : Fin n, if j ∈ hkNeighbors ε x i then g i j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_ite_mem, Finset.univ_inter]
  have hR : (∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, g j i) =
      ∑ i : Fin n, ∑ j : Fin n, if j ∈ hkNeighbors ε x i then g j i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mem_hkNeighbors_iff, dist_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Express `∑ i, ∑ j ∈ N_i, ‖y i - y j‖^2` as `2 * ∑ i, ∑ j ∈ N_i, ⟪y i, y i - y j⟫_ℝ`. -/
private theorem sum_hkNeighbors_norm_sub_sq {n : ℕ} (ε : ℝ) (x y : Fin n → E) :
    (∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ‖y i - y j‖ ^ 2) =
      2 * ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ⟪y i, y i - y j⟫_ℝ := by
  let d : Fin n → ℝ := fun i ↦ ((hkNeighbors ε x i).card : ℝ)
  have hsymm : ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ‖y j‖ ^ 2 =
      ∑ i : Fin n, d i * ‖y i‖ ^ 2 := by
    rw [sum_hkNeighbors_symm ε x (fun _ j ↦ ‖y j‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have h1 : ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ‖y i - y j‖ ^ 2 =
      ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i,
        (‖y i‖ ^ 2 + ‖y j‖ ^ 2 - 2 * ⟪y i, y j⟫_ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_sub_sq_real]; ring
  have h2 : ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ‖y i‖ ^ 2 =
      ∑ i : Fin n, d i * ‖y i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  simp_rw [inner_sub_right, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    real_inner_self_eq_norm_sq]
  rw [h1]
  simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [h2, hsymm]
  dsimp [d]
  ring

/-- Energy dissipation step: `2 * ∑ i, ‖x' i - x i‖^2 ≤ lyapV ε x - lyapV ε x'` for `0 ≤ ε`. -/
private theorem two_mul_sum_step_sq_le_lyapV_diff {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (x : Fin n → E) :
    2 * ∑ i : Fin n, ‖hkStep ε x i - x i‖ ^ 2 ≤ lyapV ε x - lyapV ε (hkStep ε x) := by
  classical
  let x' : Fin n → E := hkStep ε x
  let u : Fin n → E := fun i ↦ x i - x' i
  let d : Fin n → ℝ := fun i ↦ ((hkNeighbors ε x i).card : ℝ)
  have hx'_sum : ∀ i, ∑ j ∈ hkNeighbors ε x i, x j = d i • x' i := by
    intro i
    dsimp [x', d]
    rw [hkStep_apply, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr
      (card_hkNeighbors_pos hε x i).ne'), one_smul]
  have hu_sum : ∀ i, ∑ j ∈ hkNeighbors ε x i, (x i - x j) = d i • u i := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_const, hx'_sum i, ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp [u, d]
    rw [← smul_sub]
  let S1 : ℝ := ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ‖x i - x j‖ ^ 2
  let S2 : ℝ := ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ‖x' i - x' j‖ ^ 2
  have hS_lyap : S1 - S2 ≤ 2 * (lyapV ε x - lyapV ε x') := by
    dsimp [lyapV, S1, S2]
    rw [← mul_sub, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, min (‖x i - x j‖ ^ 2) (ε ^ 2) -
        ∑ i : Fin n, ∑ j : Fin n, min (‖x' i - x' j‖ ^ 2) (ε ^ 2) =
        (∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i,
          (min (‖x i - x j‖ ^ 2) (ε ^ 2) - min (‖x' i - x' j‖ ^ 2) (ε ^ 2))) +
        ∑ i : Fin n, ∑ j ∈ (hkNeighbors ε x i)ᶜ,
          (min (‖x i - x j‖ ^ 2) (ε ^ 2) - min (‖x' i - x' j‖ ^ 2) (ε ^ 2)) := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (Finset.sum_add_sum_compl (hkNeighbors ε x i) _).symm
    rw [hsplit]
    have hge1 : S1 - S2 ≤ ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i,
        (min (‖x i - x j‖ ^ 2) (ε ^ 2) - min (‖x' i - x' j‖ ^ 2) (ε ^ 2)) := by
      dsimp [S1, S2]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hdist : ‖x i - x j‖ ≤ ε := by
        rw [← dist_eq_norm, dist_comm]
        exact (mem_hkNeighbors_iff ε x i j).mp hj
      have hsq : ‖x i - x j‖ ^ 2 ≤ ε ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x i - x j)]) hdist
      rw [min_eq_left hsq]
      exact sub_le_sub_left (min_le_left _ _) _
    have hge2 : 0 ≤ ∑ i : Fin n, ∑ j ∈ (hkNeighbors ε x i)ᶜ,
        (min (‖x i - x j‖ ^ 2) (ε ^ 2) - min (‖x' i - x' j‖ ^ 2) (ε ^ 2)) := by
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
      have hdist : ε < ‖x i - x j‖ := by
        rw [← dist_eq_norm, dist_comm]
        exact not_le.mp ((Finset.mem_compl.mp hj) ∘ (mem_hkNeighbors_iff ε x i j).mpr)
      have hsq : ε ^ 2 ≤ ‖x i - x j‖ ^ 2 := sq_le_sq' (by linarith) hdist.le
      rw [min_eq_right hsq, sub_nonneg]
      exact min_le_right _ _
    linarith
  have hinner_swap : ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ⟪x i, u i - u j⟫_ℝ =
      ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ⟪u i, x i - x j⟫_ℝ := by
    have hL : 2 * ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ⟪x i, u i - u j⟫_ℝ =
        ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ⟪x i - x j, u i - u j⟫_ℝ := by
      have hswap := sum_hkNeighbors_symm ε x (fun i j ↦ ⟪x i, u i - u j⟫_ℝ)
      calc 2 * ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ⟪x i, u i - u j⟫_ℝ
          = (∑ i, ∑ j ∈ hkNeighbors ε x i, ⟪x i, u i - u j⟫_ℝ) +
              (∑ i, ∑ j ∈ hkNeighbors ε x i, ⟪x j, u j - u i⟫_ℝ) := by
              rw [two_mul]; nth_rw 2 [hswap]
        _ = ∑ i, ∑ j ∈ hkNeighbors ε x i, (⟪x i, u i - u j⟫_ℝ + ⟪x j, u j - u i⟫_ℝ) := by
              simp_rw [← Finset.sum_add_distrib]
        _ = ∑ i, ∑ j ∈ hkNeighbors ε x i, ⟪x i - x j, u i - u j⟫_ℝ := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [inner_sub_left, ← neg_sub (u i) (u j), inner_neg_right]; ring
    have hR : 2 * ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ⟪u i, x i - x j⟫_ℝ =
        ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ⟪x i - x j, u i - u j⟫_ℝ := by
      have hswap := sum_hkNeighbors_symm ε x (fun i j ↦ ⟪u i, x i - x j⟫_ℝ)
      calc 2 * ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ⟪u i, x i - x j⟫_ℝ
          = (∑ i, ∑ j ∈ hkNeighbors ε x i, ⟪u i, x i - x j⟫_ℝ) +
              (∑ i, ∑ j ∈ hkNeighbors ε x i, ⟪u j, x j - x i⟫_ℝ) := by
              rw [two_mul]; nth_rw 2 [hswap]
        _ = ∑ i, ∑ j ∈ hkNeighbors ε x i, ⟪x i - x j, u i - u j⟫_ℝ := by
              simp_rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [inner_sub_left, inner_sub_right, real_inner_comm (x i),
                real_inner_comm (x j)]
              ring
    linarith
  have hS_eq_sum : S1 - S2 = ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ‖u i + u j‖ ^ 2 := by
    have hx'_u : ∀ i, x' i = x i - u i := fun i ↦ by dsimp [u]; abel
    have hdiff_Q : S1 - S2 =
        4 * ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ⟪u i, x i - x j⟫_ℝ -
          2 * ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ⟪u i, u i - u j⟫_ℝ := by
      have hS1 := sum_hkNeighbors_norm_sub_sq ε x x
      have hS2 := sum_hkNeighbors_norm_sub_sq ε x x'
      have hS2' : ∑ i, ∑ j ∈ hkNeighbors ε x i, ⟪x' i, x' i - x' j⟫_ℝ =
          (∑ i, ∑ j ∈ hkNeighbors ε x i, ⟪x i, x i - x j⟫_ℝ) -
            (∑ i, ∑ j ∈ hkNeighbors ε x i, ⟪x i, u i - u j⟫_ℝ) -
            (∑ i, ∑ j ∈ hkNeighbors ε x i, ⟪u i, x i - x j⟫_ℝ) +
            (∑ i, ∑ j ∈ hkNeighbors ε x i, ⟪u i, u i - u j⟫_ℝ) := by
        simp_rw [hx'_u, show ∀ i j, (x i - u i) - (x j - u j) = (x i - x j) - (u i - u j) from
          fun _ _ ↦ by abel, inner_sub_left, inner_sub_right]
        simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        ring
      change S1 = _ at hS1
      change S2 = _ at hS2
      rw [hS1, hS2, hS2', hinner_swap]
      ring
    have hu_first : ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ⟪u i, x i - x j⟫_ℝ =
        ∑ i : Fin n, d i * ‖u i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← inner_sum, hu_sum i, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hu_second : 2 * ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ⟪u i, u i - u j⟫_ℝ =
        ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ‖u i - u j‖ ^ 2 :=
      (sum_hkNeighbors_norm_sub_sq ε x u).symm
    have hpara : ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ‖u i - u j‖ ^ 2 +
        ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ‖u i + u j‖ ^ 2 =
        4 * ∑ i : Fin n, d i * ‖u i‖ ^ 2 := by
      have h2 : ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ‖u i‖ ^ 2 =
          ∑ i : Fin n, d i * ‖u i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      have hsymm_u : ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ‖u j‖ ^ 2 =
          ∑ i : Fin n, d i * ‖u i‖ ^ 2 := by
        rw [sum_hkNeighbors_symm ε x (fun _ j ↦ ‖u j‖ ^ 2)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.sum_add_distrib]
      have hid : ∀ i j, ‖u i - u j‖ ^ 2 + ‖u i + u j‖ ^ 2 = 2 * ‖u i‖ ^ 2 + 2 * ‖u j‖ ^ 2 := by
        intro i j; rw [norm_sub_sq_real, norm_add_sq_real]; ring
      simp_rw [← Finset.sum_add_distrib, hid, Finset.sum_add_distrib, ← Finset.mul_sum, h2,
        hsymm_u]
      ring
    linarith
  have hdiag : 4 * ∑ i : Fin n, ‖x' i - x i‖ ^ 2 ≤ S1 - S2 := by
    rw [hS_eq_sum]
    have hterm : ∀ i : Fin n, 4 * ‖x' i - x i‖ ^ 2 ≤
        ∑ j ∈ hkNeighbors ε x i, ‖u i + u j‖ ^ 2 := by
      intro i
      have hmem : i ∈ hkNeighbors ε x i := self_mem_hkNeighbors hε x i
      have hsplit := (Finset.add_sum_erase _ (fun j ↦ ‖u i + u j‖ ^ 2) hmem).symm
      have hnn : 0 ≤ ∑ j ∈ (hkNeighbors ε x i).erase i, ‖u i + u j‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hdiag_i : ‖u i + u i‖ ^ 2 = 4 * ‖x' i - x i‖ ^ 2 := by
        rw [← two_smul ℝ (u i), norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
          show ‖u i‖ = ‖x' i - x i‖ from by dsimp [u]; rw [norm_sub_rev]]
        ring
      linarith
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  linarith

/-- Uniform norm bound along any synchronous HK trajectory (`0 ≤ ε`). -/
private theorem norm_hkTrajectory_le {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (x₀ : Fin n → E) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (t : ℕ) (i : Fin n), ‖hkTrajectory ε x₀ t i‖ ≤ R := by
  by_cases hn : 0 < n
  · let R : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i ↦ ‖x₀ i‖
    refine ⟨R, le_trans (norm_nonneg _) (Finset.le_sup' (fun i ↦ ‖x₀ i‖)
      (Finset.mem_univ ⟨0, hn⟩)), fun t ↦ ?_⟩
    induction t with
    | zero =>
      intro i
      rw [hkTrajectory_zero]
      exact Finset.le_sup' (fun j ↦ ‖x₀ j‖) (Finset.mem_univ i)
    | succ t ih =>
      intro i
      rw [hkTrajectory_succ, hkStep_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hpos : (0 : ℝ) < (hkNeighbors ε (hkTrajectory ε x₀ t) i).card :=
        Nat.cast_pos.mpr (card_hkNeighbors_pos hε _ i)
      calc ((hkNeighbors ε (hkTrajectory ε x₀ t) i).card : ℝ)⁻¹ *
              ‖∑ j ∈ hkNeighbors ε (hkTrajectory ε x₀ t) i, hkTrajectory ε x₀ t j‖
          ≤ ((hkNeighbors ε (hkTrajectory ε x₀ t) i).card : ℝ)⁻¹ *
              ∑ j ∈ hkNeighbors ε (hkTrajectory ε x₀ t) i, ‖hkTrajectory ε x₀ t j‖ := by
                gcongr
                exact norm_sum_le _ _
        _ ≤ ((hkNeighbors ε (hkTrajectory ε x₀ t) i).card : ℝ)⁻¹ *
              ∑ _j ∈ hkNeighbors ε (hkTrajectory ε x₀ t) i, R := by
                gcongr with j hj
                exact ih j
        _ = R := by
              rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne']
  · exact ⟨0, le_rfl, fun _ i ↦ False.elim (hn i.pos)⟩

/-- Any reachable pair `u, v` in a finite graph has a walk of length at most `n`. -/
private theorem exists_walk_length_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} (h : G.Reachable u v) : ∃ w : G.Walk u v, w.length ≤ Fintype.card V := by
  classical
  obtain ⟨w⟩ := h
  refine ⟨w.bypass, ?_⟩
  have hnodup : w.bypass.support.Nodup := w.bypass_isPath.support_nodup
  have hlen : w.bypass.support.length = w.bypass.length + 1 := SimpleGraph.Walk.length_support _
  have hle : w.bypass.support.length ≤ Fintype.card V := hnodup.length_le_card
  omega

/-- Consensus theorem for inner product spaces: if `hkGraph ε (hkTrajectory ε x₀ t)` remains
connected at every time step `t : ℕ`, then the trajectory converges to consensus. -/
theorem isConsensus_of_forall_connected {n : ℕ} {ε : ℝ} {x₀ : Fin n → E}
    (hconn : ∀ t : ℕ, (hkGraph ε (hkTrajectory ε x₀ t)).Connected) : IsConsensus ε x₀ := by
  by_cases hn : n ≤ 1
  · have hzero : ∀ t, hkDiameter (hkTrajectory ε x₀ t) = 0 := by
      intro t
      refine le_antisymm (hkDiameter_le le_rfl fun i j ↦ ?_) (hkDiameter_nonneg _)
      have hij : i = j := Fin.ext (by omega)
      rw [hij, dist_self]
    rw [isConsensus_iff]
    simp [hzero]
  have hn2 : 2 ≤ n := by omega
  have hε : 0 ≤ ε := by
    obtain ⟨w⟩ := (hconn 0).preconnected ⟨0, by omega⟩ ⟨1, by omega⟩
    cases w with
    | cons huv _ => exact dist_nonneg.trans ((hkGraph_adj ε _ _ _).mp huv).2
  let stepSq : ℕ → ℝ := fun t ↦
    ∑ i : Fin n, ‖hkTrajectory ε x₀ (t + 1) i - hkTrajectory ε x₀ t i‖ ^ 2
  have hstep_nn : ∀ t, 0 ≤ stepSq t := fun t ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_le : ∀ T : ℕ, ∑ t ∈ Finset.range T, stepSq t ≤ lyapV ε x₀ / 2 := by
    intro T
    have htele : ∑ t ∈ Finset.range T, 2 * stepSq t ≤
        lyapV ε x₀ - lyapV ε (hkTrajectory ε x₀ T) := by
      induction T with
      | zero => simp
      | succ T ih =>
        rw [Finset.sum_range_succ]
        have hstepT := two_mul_sum_step_sq_le_lyapV_diff hε (hkTrajectory ε x₀ T)
        have hsq : stepSq T =
            ∑ i : Fin n, ‖hkStep ε (hkTrajectory ε x₀ T) i - hkTrajectory ε x₀ T i‖ ^ 2 := by
          simp [stepSq, hkTrajectory_succ]
        rw [← hsq, ← hkTrajectory_succ] at hstepT
        linarith
    have hT := htele.trans (sub_le_self _ (lyapV_nonneg ε _))
    rw [← Finset.mul_sum] at hT
    linarith
  have htend_stepSq : Tendsto stepSq atTop (nhds 0) :=
    (summable_of_sum_range_le hstep_nn hsum_le).tendsto_atTop_zero
  obtain ⟨R, hR_nn, hR⟩ := norm_hkTrajectory_le hε x₀
  let edgeSq : ℕ → ℝ := fun t ↦
    ∑ i : Fin n, ∑ j ∈ hkNeighbors ε (hkTrajectory ε x₀ t) i,
      ‖hkTrajectory ε x₀ t i - hkTrajectory ε x₀ t j‖ ^ 2
  have hedgeSq_bound : ∀ t : ℕ,
      edgeSq t ≤ 2 * (n : ℝ) ^ 2 * R * Real.sqrt (stepSq t) := by
    intro t
    let x := hkTrajectory ε x₀ t
    let x' := hkStep ε x
    have hx'_eq : hkTrajectory ε x₀ (t + 1) = x' := hkTrajectory_succ ε x₀ t
    have hid : edgeSq t = 2 * ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ⟪x i, x i - x j⟫_ℝ :=
      sum_hkNeighbors_norm_sub_sq ε x x
    have hinner : ∀ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ⟪x i, x i - x j⟫_ℝ =
        ((hkNeighbors ε x i).card : ℝ) * ⟪x i, x i - x' i⟫_ℝ := by
      intro i
      rw [← inner_sum, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
      have hx'_sum : ∑ j ∈ hkNeighbors ε x i, x j =
          ((hkNeighbors ε x i).card : ℝ) • x' i := by
        dsimp [x']
        rw [hkStep_apply, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr
          (card_hkNeighbors_pos hε x i).ne'), one_smul]
      rw [hx'_sum, ← smul_sub, real_inner_smul_right]
    have hstep_le : ∀ i : Fin n, ‖x i - x' i‖ ≤ Real.sqrt (stepSq t) := by
      intro i
      rw [← Real.sqrt_sq (norm_nonneg (x i - x' i))]
      refine Real.sqrt_le_sqrt ?_
      have hi_mem : i ∈ Finset.univ := Finset.mem_univ i
      have hsq : ‖x i - x' i‖ ^ 2 = ‖hkTrajectory ε x₀ (t + 1) i - x i‖ ^ 2 := by
        rw [hx'_eq, norm_sub_rev]
      rw [hsq]
      exact Finset.single_le_sum (f := fun k ↦ ‖hkTrajectory ε x₀ (t + 1) k - x k‖ ^ 2)
        (fun k _ ↦ sq_nonneg _) hi_mem
    rw [hid]
    calc 2 * ∑ i : Fin n, ∑ j ∈ hkNeighbors ε x i, ⟪x i, x i - x j⟫_ℝ
        = 2 * ∑ i : Fin n, ((hkNeighbors ε x i).card : ℝ) * ⟪x i, x i - x' i⟫_ℝ := by
            simp_rw [hinner]
      _ ≤ 2 * ∑ i : Fin n, (n : ℝ) * (R * Real.sqrt (stepSq t)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
            have hd_le : ((hkNeighbors ε x i).card : ℝ) ≤ n := by
              exact_mod_cast (Finset.card_le_univ (hkNeighbors ε x i)).trans_eq
                (Fintype.card_fin n)
            have hcs : ⟪x i, x i - x' i⟫_ℝ ≤ R * Real.sqrt (stepSq t) :=
              (real_inner_le_norm _ _).trans (mul_le_mul (hR t i) (hstep_le i)
                (norm_nonneg _) hR_nn)
            exact (mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg _)).trans
              (mul_le_mul_of_nonneg_right hd_le (by positivity))
      _ = 2 * (n : ℝ) ^ 2 * R * Real.sqrt (stepSq t) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  have htend_edgeSq : Tendsto edgeSq atTop (nhds 0) := by
    have htop : Tendsto (fun t ↦ 2 * (n : ℝ) ^ 2 * R * Real.sqrt (stepSq t)) atTop (nhds 0) := by
      have hs : Tendsto (fun t ↦ Real.sqrt (stepSq t)) atTop (nhds 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp htend_stepSq
      simpa using hs.const_mul (2 * (n : ℝ) ^ 2 * R)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop ?_ hedgeSq_bound
    intro t
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hdiam_le : ∀ t : ℕ, hkDiameter (hkTrajectory ε x₀ t) ≤ (n : ℝ) * Real.sqrt (edgeSq t) := by
    intro t
    refine hkDiameter_le (by positivity) fun i j ↦ ?_
    obtain ⟨w, hwlen⟩ := exists_walk_length_le_card ((hconn t).preconnected i j)
    have hwalk_bound : ∀ {a b : Fin n} (p : (hkGraph ε (hkTrajectory ε x₀ t)).Walk a b),
        dist (hkTrajectory ε x₀ t a) (hkTrajectory ε x₀ t b) ≤
          (p.length : ℝ) * Real.sqrt (edgeSq t) := by
      intro a b p
      induction p with
      | nil => simp
      | @cons u v z huv q ih =>
        have huv_dist : dist (hkTrajectory ε x₀ t u) (hkTrajectory ε x₀ t v) ≤
            Real.sqrt (edgeSq t) := by
          rw [← Real.sqrt_sq dist_nonneg]
          refine Real.sqrt_le_sqrt ?_
          rw [dist_eq_norm]
          have hv_mem : v ∈ hkNeighbors ε (hkTrajectory ε x₀ t) u :=
            (mem_hkNeighbors_iff ε _ u v).mpr (by
              rw [dist_comm]; exact ((hkGraph_adj ε _ u v).mp huv).2)
          have h1 : ‖hkTrajectory ε x₀ t u - hkTrajectory ε x₀ t v‖ ^ 2 ≤
              ∑ k ∈ hkNeighbors ε (hkTrajectory ε x₀ t) u,
                ‖hkTrajectory ε x₀ t u - hkTrajectory ε x₀ t k‖ ^ 2 :=
            Finset.single_le_sum (f := fun k ↦ ‖hkTrajectory ε x₀ t u - hkTrajectory ε x₀ t k‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) hv_mem
          exact h1.trans (Finset.single_le_sum
            (f := fun a ↦ ∑ k ∈ hkNeighbors ε (hkTrajectory ε x₀ t) a,
              ‖hkTrajectory ε x₀ t a - hkTrajectory ε x₀ t k‖ ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ u))
        have hlen : ((SimpleGraph.Walk.cons huv q).length : ℝ) = (q.length : ℝ) + 1 := by simp
        rw [hlen]
        linarith [dist_triangle (hkTrajectory ε x₀ t u) (hkTrajectory ε x₀ t v)
          (hkTrajectory ε x₀ t z)]
    have hw_real : (w.length : ℝ) ≤ n := by exact_mod_cast (by simpa [Fintype.card_fin] using hwlen)
    exact (hwalk_bound w).trans (mul_le_mul_of_nonneg_right hw_real (Real.sqrt_nonneg _))
  have htop_diam : Tendsto (fun t ↦ (n : ℝ) * Real.sqrt (edgeSq t)) atTop (nhds 0) := by
    have hs : Tendsto (fun t ↦ Real.sqrt (edgeSq t)) atTop (nhds 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp htend_edgeSq
    simpa using hs.const_mul (n : ℝ)
  rw [isConsensus_iff]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop_diam
    (fun _ ↦ hkDiameter_nonneg _) hdiam_le

/-- Consensus for `n ≤ 4` agents whenever the initial interaction graph is connected (`pT1`
first part). -/
theorem isConsensus_of_connected_le_four {n : ℕ} (hn : n ≤ 4) {ε : ℝ} {x₀ : Fin n → E}
    (hconn : (hkGraph ε x₀).Connected) : IsConsensus ε x₀ :=
  isConsensus_of_forall_connected (connected_hkTrajectory_of_le_four hn hconn)

end LyapunovConsensus

section NonVacuity

/-- Intended-domain sanity check: for `n = 4` and `ε = 1`, the linearly spaced profile
`![0, 1, 2, 3]` in `ℝ` has a connected interaction graph and therefore satisfies both `pL4` and
`isConsensus_of_connected_le_four`. -/
theorem pL4_nonvacuity_fin_four :
    let x₀ : Fin 4 → ℝ := ![0, 1, 2, 3]
    (hkGraph 1 x₀).Connected ∧ IsConsensus 1 x₀ := by
  intro x₀
  have hconn : (hkGraph 1 x₀).Connected := by
    have : Nonempty (Fin 4) := ⟨0⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    suffices h0 : ∀ w : Fin 4, (hkGraph 1 x₀).Reachable 0 w by
      exact (h0 u).symm.trans (h0 v)
    intro w
    have h01 : (hkGraph 1 x₀).Adj 0 1 := by
      rw [hkGraph_adj]; refine ⟨by decide, ?_⟩
      simp [x₀, Real.dist_eq]
    have h12 : (hkGraph 1 x₀).Adj 1 2 := by
      rw [hkGraph_adj]; refine ⟨by decide, ?_⟩
      simp [x₀, Real.dist_eq]; norm_num
    have h23 : (hkGraph 1 x₀).Adj 2 3 := by
      rw [hkGraph_adj]; refine ⟨by decide, ?_⟩
      simp [x₀, Real.dist_eq]; norm_num
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  exact ⟨hconn, isConsensus_of_connected_le_four (by norm_num) hconn⟩

end NonVacuity

end Papers.arxiv_2103_02756

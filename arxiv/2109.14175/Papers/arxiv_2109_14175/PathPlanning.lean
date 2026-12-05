module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chaoyi Chen, Mengchi Cai, Jiawei Wang, Kai Li,
Qing Xu, Jianqiang Wang, and Keqiang Li, "Cooperation Method of Connected and Automated Vehicles
at Unsignalized Intersections: Lane Changing and Arrival Scheduling", arXiv:2109.14175 (v1),
https://arxiv.org/abs/2109.14175. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2109_14175.Assignment

import Mathlib.Algebra.BigOperators.Fin

/-!
# Conflict-Free Orthogonal Path Planning and Iterative Assignment-Path Optimality

Lean 4 formalization (under standard Lean axioms) of orthogonal relative-coordinate-system (RCS)
grid trajectories, the four lane-changing conflict types, collision-free path characterizations,
path-cost lower bounds via the Euclidean triangle inequality, large-horizon collision-free path
existence, finite attainment of optimal per-assignment plans, and global optimality of the
iterative assignment and path-planning branch-and-bound procedure from Sections III-C, III-D, and
III-E of Chaoyi Chen, Mengchi Cai, Jiawei Wang, Kai Li, Qing Xu, Jianqiang Wang, and Keqiang Li,
*Cooperation Method of Connected and Automated Vehicles at Unsignalized Intersections: Lane
Changing and Arrival Scheduling* (`arXiv:2109.14175v1`).

## Main declarations

- **Orthogonal grid steps and discrete trajectory plans**:
  - `Papers.arxiv_2109_14175.manhattanDistGrid`, `Papers.arxiv_2109_14175.IsOrthogonalStep`,
    `Papers.arxiv_2109_14175.not_isOrthogonalStep_diagonal`,
    `Papers.arxiv_2109_14175.euclideanDistGrid_of_isOrthogonalStep`.
  - `Papers.arxiv_2109_14175.IsOrthogonalPlan`, `Papers.arxiv_2109_14175.RealizesAssignment`.
- **Lane-changing conflict taxonomy and collision-free characterization**:
  - `Papers.arxiv_2109_14175.HasVertexConflict`, `Papers.arxiv_2109_14175.HasNodeConflictI`,
    `Papers.arxiv_2109_14175.HasNodeConflictII`, `Papers.arxiv_2109_14175.HasEdgeConflict`,
    `Papers.arxiv_2109_14175.HasIntermediateConflict`,
    `Papers.arxiv_2109_14175.hasVertexConflict_iff`.
  - `Papers.arxiv_2109_14175.IsCollisionFreePlan`,
    `Papers.arxiv_2109_14175.isCollisionFreePlan_iff`,
    `Papers.arxiv_2109_14175.IsFeasibleCollisionFreePlan`,
    `Papers.arxiv_2109_14175.IsFeasibleCollisionFreePlan.injective_primary`,
    `Papers.arxiv_2109_14175.IsFeasibleCollisionFreePlan.injective_target`.
- **Path-cost functional and assignment-cost lower bound**:
  - `Papers.arxiv_2109_14175.vehiclePathCost`,
    `Papers.arxiv_2109_14175.euclideanDistGrid_le_vehiclePathCost`,
    `Papers.arxiv_2109_14175.planCost`,
    `Papers.arxiv_2109_14175.permAssignmentObjective_le_planCost`.
- **Large-horizon collision-free path existence**:
  - `Papers.arxiv_2109_14175.exists_isFeasibleCollisionFreePlan_of_injective`.
- **Finite attainment and global optimality of iterative branch-and-bound**:
  - `Papers.arxiv_2109_14175.finite_isFeasibleCollisionFreePlan`,
    `Papers.arxiv_2109_14175.IsOptimalPlanForAssignment`,
    `Papers.arxiv_2109_14175.exists_isOptimalPlanForAssignment`,
    `Papers.arxiv_2109_14175.iterative_branchAndBound_global_optimal`,
    `Papers.arxiv_2109_14175.iterative_branchAndBound_global_optimal_of_strict_gt`.
  - `Papers.arxiv_2109_14175.exists_early_stopping_witness_two_vehicles`,
    `Papers.arxiv_2109_14175.exists_collision_detour_strictly_gt_assignment_cost`.

## Source correspondence

- `bare_jrnl_v1.tex` (`arXiv:2109.14175v1`):
  - Section III-C (Fig. `\label{fig:ConflictRelationships}`, subfigures `\label{fig:Node_Conflict}`,
    `\label{fig:Node_Conflict2}`, `\label{fig:Edge_Conflict}`, `\label{fig:Intermediate_Conflict}`,
    lines 665–685): orthogonal-only movement regulation on $\mathbb{N} \times \mathbb{N}$
    (`IsOrthogonalStep`, `IsOrthogonalPlan`) and the four lane-changing conflict classes (Node
    Conflict I, Node Conflict II, Edge Conflict, and Intermediate Conflict).
  - Section III-D (Eq. (6), Algorithm 1 `\label{algo:CBS}`, lines 686–728): $N$-vehicle discrete
    trajectory sets $P_k = [p_{it}]$ over horizon $T$ realizing assignment endpoints
    (`RealizesAssignment`, `IsFeasibleCollisionFreePlan`), large-horizon collision-free feasibility
    (`exists_isFeasibleCollisionFreePlan_of_injective`), and the lower bound $C_k \le C'_k$ between
    assignment cost and collision-free path cost (`permAssignmentObjective_le_planCost`).
  - Section III-E (`\label{Sec:PathPlanning}`, Fig. `\label{fig:ConflictBasedSearching}`,
    `\label{fig:CBS_flow}`, and the global optimality theorem on lines 747–753): iterative
    enumeration of ranked assignments $A_1, A_2, \dots$ with stopping test against the incumbent
    best path cost $C'_{\min}$ and global optimality over all assignments and collision-free plans
    (`iterative_branchAndBound_global_optimal`).

## Formalization notes

- **Section III-D, Algorithm 1 (`\label{algo:CBS}`, `bare_jrnl_v1.tex`, lines 703–728, and Section
  III-E, lines 747–753, `arXiv:2109.14175v1`)**: Algorithm 1 accumulates encountered conflict
  points into per-vehicle obstacle sets $F_i$ inside a single loop without branching over conflict
  resolutions, whereas standard Conflict-Based Search branches on conflict constraints in a
  best-first tree to guarantee per-assignment optimality. Moreover, the global optimality proof on
  lines 751–753 implicitly requires each explored plan $P_r$ ($1 \le r \le k$) to be cost-minimal
  among all collision-free plans realizing assignment $A_r$ (otherwise another plan realizing an
  already-explored assignment $A_r$ with $r \le k$ could have strictly lower cost than $C'_i$). In
  `Papers.arxiv_2109_14175.iterative_branchAndBound_global_optimal`, per-assignment optimality on
  the explored prefix is stated explicitly, with finite existence proved unconditionally in
  `Papers.arxiv_2109_14175.exists_isOptimalPlanForAssignment`.
- **Section III-E (`bare_jrnl_v1.tex`, line 752, `arXiv:2109.14175v1`)**: In the global optimality
  proof, after setting $C'_i = \min(C'_1, \dots, C'_k)$ over the $k$ explored assignments, line 752
  considers an unexplored index $j > k$ and writes $C_j \ge C_k > C'_{\min} = C'_i$ (and then
  summarizes $C'_j \ge C_j \ge C_k \ge C'_i$, which does not strictly contradict $C'_j \le C'_i$ at
  equality when proving uniqueness, though $C'_j \ge C'_i$ already establishes weak global
  optimality). In the flowchart (`\label{fig:CBS_flow}`) and prose on line 745, after evaluating
  $P_1, \dots, P_k$, the stopping test compares $C'_{\min}$ against the next unexplored assignment
  cost $C_{k+1}$ ($0$-indexed `assigns[k]`), and weak inequality $C'_{\min} \le C_{k+1}$ already
  suffices for global optimality (`iterative_branchAndBound_global_optimal`).
-/

@[expose] public section

namespace Papers.arxiv_2109_14175

/-! ### Orthogonal grid steps and discrete trajectory plans -/

section OrthogonalGridPaths

/-- Manhattan ($L^1$) distance $|q_1 - p_1| + |q_2 - p_2|$ between two lattice points
$p, q \in \mathbb{N} \times \mathbb{N}$ in the relative coordinate system. -/
def manhattanDistGrid (p q : ℕ × ℕ) : ℕ :=
  Int.natAbs ((q.1 : ℤ) - p.1) + Int.natAbs ((q.2 : ℤ) - p.2)

/-- Unfolding identity for `manhattanDistGrid`. -/
theorem manhattanDistGrid_def (p q : ℕ × ℕ) :
    manhattanDistGrid p q = Int.natAbs ((q.1 : ℤ) - p.1) + Int.natAbs ((q.2 : ℤ) - p.2) :=
  rfl

@[simp, grind =]
theorem manhattanDistGrid_self (p : ℕ × ℕ) :
    manhattanDistGrid p p = 0 := by
  simp [manhattanDistGrid]

/-- Symmetry of `manhattanDistGrid`. -/
theorem manhattanDistGrid_comm (p q : ℕ × ℕ) :
    manhattanDistGrid p q = manhattanDistGrid q p := by
  rw [manhattanDistGrid_def, manhattanDistGrid_def, ← Int.natAbs_neg ((q.1 : ℤ) - p.1),
    ← Int.natAbs_neg ((q.2 : ℤ) - p.2)]
  congr 1 <;> ring_nf

@[simp, grind =]
theorem manhattanDistGrid_eq_zero_iff {p q : ℕ × ℕ} :
    manhattanDistGrid p q = 0 ↔ p = q := by
  rw [manhattanDistGrid_def, Nat.add_eq_zero_iff, Int.natAbs_eq_zero, Int.natAbs_eq_zero,
    sub_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact Prod.ext (Int.ofNat.inj h1.symm) (Int.ofNat.inj h2.symm)
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- A single-step transition from $p$ to $q$ in $\mathbb{N} \times \mathbb{N}$ is orthogonal if the
vehicle either waits in place or moves by one unit along a single coordinate axis
(`manhattanDistGrid p q ≤ 1`), prohibiting diagonal movement. -/
def IsOrthogonalStep (p q : ℕ × ℕ) : Prop :=
  manhattanDistGrid p q ≤ 1

/-- Unfolding equivalence for `IsOrthogonalStep`. -/
theorem isOrthogonalStep_def (p q : ℕ × ℕ) :
    IsOrthogonalStep p q ↔ manhattanDistGrid p q ≤ 1 :=
  Iff.rfl

@[simp]
theorem isOrthogonalStep_self (p : ℕ × ℕ) :
    IsOrthogonalStep p p := by
  simp [IsOrthogonalStep]

/-- Symmetry of `IsOrthogonalStep`. -/
theorem IsOrthogonalStep.symm {p q : ℕ × ℕ} (h : IsOrthogonalStep p q) :
    IsOrthogonalStep q p := by
  rwa [isOrthogonalStep_def, manhattanDistGrid_comm]

/-- Symmetric equivalence for `IsOrthogonalStep`. -/
theorem isOrthogonalStep_comm (p q : ℕ × ℕ) :
    IsOrthogonalStep p q ↔ IsOrthogonalStep q p :=
  ⟨IsOrthogonalStep.symm, IsOrthogonalStep.symm⟩

/-- Diagonal unit transitions are prohibited by `IsOrthogonalStep`. -/
theorem not_isOrthogonalStep_diagonal :
    ¬ IsOrthogonalStep (0, 0) (1, 1) := by
  rw [isOrthogonalStep_def]
  decide

/-- Under `IsOrthogonalStep p q`, each coordinate changes by at most $1$ in either direction. -/
theorem coord_le_succ_of_isOrthogonalStep {p q : ℕ × ℕ} (h : IsOrthogonalStep p q) :
    q.1 ≤ p.1 + 1 ∧ q.2 ≤ p.2 + 1 ∧ p.1 ≤ q.1 + 1 ∧ p.2 ≤ q.2 + 1 := by
  rw [isOrthogonalStep_def, manhattanDistGrid_def] at h
  omega

private lemma sq_sub_natCast_eq_sq_natAbs (m n : ℕ) :
    ((n : ℝ) - m) ^ 2 = (Int.natAbs ((n : ℤ) - m) : ℝ) ^ 2 := by
  rcases le_total m n with hmn | hnm
  · have habs : Int.natAbs ((n : ℤ) - m) = n - m := by omega
    rw [habs, Nat.cast_sub hmn]
  · have habs : Int.natAbs ((n : ℤ) - m) = m - n := by omega
    rw [habs, Nat.cast_sub hnm]
    ring

/-- Exact Euclidean step length of an orthogonal grid transition: $0$ if stationary and $1$ if
moving to an orthogonally adjacent lattice cell. -/
theorem euclideanDistGrid_of_isOrthogonalStep {p q : ℕ × ℕ} (h : IsOrthogonalStep p q) :
    euclideanDistGrid p q = if p = q then 0 else 1 := by
  split_ifs with hpq
  · subst hpq
    exact euclideanDistGrid_self p
  · have hne : manhattanDistGrid p q ≠ 0 := manhattanDistGrid_eq_zero_iff.not.mpr hpq
    rw [isOrthogonalStep_def, manhattanDistGrid_def] at h
    rw [manhattanDistGrid_def] at hne
    have hab :
        (Int.natAbs ((q.1 : ℤ) - p.1) = 1 ∧ Int.natAbs ((q.2 : ℤ) - p.2) = 0) ∨
          (Int.natAbs ((q.1 : ℤ) - p.1) = 0 ∧ Int.natAbs ((q.2 : ℤ) - p.2) = 1) := by
      omega
    rw [euclideanDistGrid_def, sq_sub_natCast_eq_sq_natAbs, sq_sub_natCast_eq_sq_natAbs]
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- An $N$-vehicle, $T$-step discrete trajectory plan $P : \mathrm{Fin}\,N \to \mathrm{Fin}(T+1)
\to \mathbb{N} \times \mathbb{N}$ is orthogonal if every vehicle executes an orthogonal step at
each time transition $t \mapsto t + 1$. -/
def IsOrthogonalPlan {N T : ℕ} (P : Fin N → Fin (T + 1) → ℕ × ℕ) : Prop :=
  ∀ (i : Fin N) (t : Fin T), IsOrthogonalStep (P i t.castSucc) (P i t.succ)

/-- Unfolding equivalence for `IsOrthogonalPlan`. -/
theorem isOrthogonalPlan_def {N T : ℕ} (P : Fin N → Fin (T + 1) → ℕ × ℕ) :
    IsOrthogonalPlan P ↔
      ∀ (i : Fin N) (t : Fin T), IsOrthogonalStep (P i t.castSucc) (P i t.succ) :=
  Iff.rfl

/-- Coordinate growth bound along an orthogonal trajectory plan: at time index $s$, vehicle $i$'s
coordinates never exceed its initial coordinates plus $s$. -/
theorem coord_le_add_time_of_isOrthogonalPlan {N T : ℕ} {P : Fin N → Fin (T + 1) → ℕ × ℕ}
    (hP : IsOrthogonalPlan P) (i : Fin N) (s : Fin (T + 1)) :
    (P i s).1 ≤ (P i 0).1 + s.1 ∧ (P i s).2 ≤ (P i 0).2 + s.1 := by
  induction s using Fin.induction with
  | zero => simp
  | succ t ih =>
    have hstep :
        (P i t.succ).1 ≤ (P i t.castSucc).1 + 1 ∧ (P i t.succ).2 ≤ (P i t.castSucc).2 + 1 := by
      have hc := coord_le_succ_of_isOrthogonalStep (hP i t)
      exact ⟨hc.1, hc.2.1⟩
    simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
    omega

/-- A trajectory plan $P$ realizes the vehicle-target assignment
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,N)$ from initial positions `primary` to target positions
`target` if each vehicle $i$ starts at `primary i` at step $0$ and finishes at `target (σ i)` at
step $T$. -/
def RealizesAssignment {N T : ℕ} (primary target : Fin N → ℕ × ℕ) (σ : Equiv.Perm (Fin N))
    (P : Fin N → Fin (T + 1) → ℕ × ℕ) : Prop :=
  (∀ i, P i 0 = primary i) ∧ (∀ i, P i (Fin.last T) = target (σ i))

/-- Unfolding equivalence for `RealizesAssignment`. -/
theorem realizesAssignment_def {N T : ℕ} (primary target : Fin N → ℕ × ℕ)
    (σ : Equiv.Perm (Fin N)) (P : Fin N → Fin (T + 1) → ℕ × ℕ) :
    RealizesAssignment primary target σ P ↔
      (∀ i, P i 0 = primary i) ∧ (∀ i, P i (Fin.last T) = target (σ i)) :=
  Iff.rfl

end OrthogonalGridPaths

/-! ### Lane-changing conflict taxonomy and collision-free characterization -/

section ConflictTypes

/-- A plan $P$ has a vertex conflict if two distinct vehicles occupy the same grid cell at some
time step $t \in \{0, \dots, T\}$. -/
def HasVertexConflict {N T : ℕ} (P : Fin N → Fin (T + 1) → ℕ × ℕ) : Prop :=
  ∃ i j : Fin N, i ≠ j ∧ ∃ t : Fin (T + 1), P i t = P j t

/-- Unfolding equivalence for `HasVertexConflict`. -/
theorem hasVertexConflict_def {N T : ℕ} (P : Fin N → Fin (T + 1) → ℕ × ℕ) :
    HasVertexConflict P ↔ ∃ i j : Fin N, i ≠ j ∧ ∃ t : Fin (T + 1), P i t = P j t :=
  Iff.rfl

/-- Node Conflict I: two distinct vehicles both move during step $t \mapsto t + 1$ and arrive at
the same grid coordinate at step $t + 1$. -/
def HasNodeConflictI {N T : ℕ} (P : Fin N → Fin (T + 1) → ℕ × ℕ) : Prop :=
  ∃ i j : Fin N, i ≠ j ∧ ∃ t : Fin T,
    P i t.succ ≠ P i t.castSucc ∧ P j t.succ ≠ P j t.castSucc ∧ P i t.succ = P j t.succ

/-- Unfolding equivalence for `HasNodeConflictI`. -/
theorem hasNodeConflictI_def {N T : ℕ} (P : Fin N → Fin (T + 1) → ℕ × ℕ) :
    HasNodeConflictI P ↔ ∃ i j : Fin N, i ≠ j ∧ ∃ t : Fin T,
      P i t.succ ≠ P i t.castSucc ∧ P j t.succ ≠ P j t.castSucc ∧ P i t.succ = P j t.succ :=
  Iff.rfl

/-- Node Conflict II: a moving vehicle enters at step $t + 1$ the grid coordinate occupied by a
distinct vehicle that remains stationary from step $t$ to step $t + 1$. -/
def HasNodeConflictII {N T : ℕ} (P : Fin N → Fin (T + 1) → ℕ × ℕ) : Prop :=
  ∃ i j : Fin N, i ≠ j ∧ ∃ t : Fin T,
    P i t.succ ≠ P i t.castSucc ∧ P j t.succ = P j t.castSucc ∧ P i t.succ = P j t.succ

/-- Unfolding equivalence for `HasNodeConflictII`. -/
theorem hasNodeConflictII_def {N T : ℕ} (P : Fin N → Fin (T + 1) → ℕ × ℕ) :
    HasNodeConflictII P ↔ ∃ i j : Fin N, i ≠ j ∧ ∃ t : Fin T,
      P i t.succ ≠ P i t.castSucc ∧ P j t.succ = P j t.castSucc ∧ P i t.succ = P j t.succ :=
  Iff.rfl

/-- Edge Conflict: two distinct vehicles swap their grid coordinates across step
$t \mapsto t + 1$. -/
def HasEdgeConflict {N T : ℕ} (P : Fin N → Fin (T + 1) → ℕ × ℕ) : Prop :=
  ∃ i j : Fin N, i ≠ j ∧ ∃ t : Fin T,
    P i t.succ = P j t.castSucc ∧ P j t.succ = P i t.castSucc

/-- Unfolding equivalence for `HasEdgeConflict`. -/
theorem hasEdgeConflict_def {N T : ℕ} (P : Fin N → Fin (T + 1) → ℕ × ℕ) :
    HasEdgeConflict P ↔ ∃ i j : Fin N, i ≠ j ∧ ∃ t : Fin T,
      P i t.succ = P j t.castSucc ∧ P j t.succ = P i t.castSucc :=
  Iff.rfl

/-- Intermediate Conflict: vehicle $i$ moves at step $t + 1$ into the grid coordinate occupied by
a distinct vehicle $j$ at step $t$ while vehicle $j$ vacates that coordinate ($p_{j, t+1} \ne
p_{j, t}$). -/
def HasIntermediateConflict {N T : ℕ} (P : Fin N → Fin (T + 1) → ℕ × ℕ) : Prop :=
  ∃ i j : Fin N, i ≠ j ∧ ∃ t : Fin T,
    P i t.succ = P j t.castSucc ∧ P j t.succ ≠ P j t.castSucc

/-- Unfolding equivalence for `HasIntermediateConflict`. -/
theorem hasIntermediateConflict_def {N T : ℕ} (P : Fin N → Fin (T + 1) → ℕ × ℕ) :
    HasIntermediateConflict P ↔ ∃ i j : Fin N, i ≠ j ∧ ∃ t : Fin T,
      P i t.succ = P j t.castSucc ∧ P j t.succ ≠ P j t.castSucc :=
  Iff.rfl

/-- Every Node Conflict I is a vertex conflict at step $t + 1$. -/
theorem HasNodeConflictI.hasVertexConflict {N T : ℕ} {P : Fin N → Fin (T + 1) → ℕ × ℕ}
    (h : HasNodeConflictI P) : HasVertexConflict P := by
  obtain ⟨i, j, hij, t, _, _, heq⟩ := h
  exact ⟨i, j, hij, t.succ, heq⟩

/-- Every Node Conflict II is a vertex conflict at step $t + 1$. -/
theorem HasNodeConflictII.hasVertexConflict {N T : ℕ} {P : Fin N → Fin (T + 1) → ℕ × ℕ}
    (h : HasNodeConflictII P) : HasVertexConflict P := by
  obtain ⟨i, j, hij, t, _, _, heq⟩ := h
  exact ⟨i, j, hij, t.succ, heq⟩

/-- Exact decomposition of `HasVertexConflict` into initial co-location at $t = 0$, Node Conflict I
(both vehicles moving into a shared cell), and Node Conflict II (one moving vehicle entering a
stationary vehicle's cell). If two vehicles are stationary at the same cell across $t \mapsto t+1$,
they already share a cell at step $t$, so induction pushes any pure stationary co-location back to
either $t = 0$ or an earlier arrival conflict. -/
theorem hasVertexConflict_iff {N T : ℕ} (P : Fin N → Fin (T + 1) → ℕ × ℕ) :
    HasVertexConflict P ↔
      (∃ i j : Fin N, i ≠ j ∧ P i 0 = P j 0) ∨ HasNodeConflictI P ∨ HasNodeConflictII P := by
  constructor
  · rintro ⟨i, j, hij, s, hs⟩
    induction s using Fin.induction with
    | zero => exact Or.inl ⟨i, j, hij, hs⟩
    | succ t ih =>
      by_cases hi : P i t.succ = P i t.castSucc
      · by_cases hj : P j t.succ = P j t.castSucc
        · apply ih
          rw [← hi, ← hj, hs]
        · exact Or.inr (Or.inr ⟨j, i, hij.symm, t, hj, hi, hs.symm⟩)
      · by_cases hj : P j t.succ = P j t.castSucc
        · exact Or.inr (Or.inr ⟨i, j, hij, t, hi, hj, hs⟩)
        · exact Or.inr (Or.inl ⟨i, j, hij, t, hi, hj, hs⟩)
  · rintro (⟨i, j, hij, h0⟩ | hI | hII)
    · exact ⟨i, j, hij, 0, h0⟩
    · exact hI.hasVertexConflict
    · exact hII.hasVertexConflict

/-- A discrete trajectory plan $P$ is collision-free if it exhibits no vertex conflicts (hence
neither initial co-location, Node Conflict I, nor Node Conflict II), no edge conflicts, and no
intermediate conflicts. -/
def IsCollisionFreePlan {N T : ℕ} (P : Fin N → Fin (T + 1) → ℕ × ℕ) : Prop :=
  ¬ HasVertexConflict P ∧ ¬ HasEdgeConflict P ∧ ¬ HasIntermediateConflict P

/-- Unfolding equivalence for `IsCollisionFreePlan`. -/
theorem isCollisionFreePlan_def {N T : ℕ} (P : Fin N → Fin (T + 1) → ℕ × ℕ) :
    IsCollisionFreePlan P ↔
      ¬ HasVertexConflict P ∧ ¬ HasEdgeConflict P ∧ ¬ HasIntermediateConflict P :=
  Iff.rfl

/-- Exact characterization of `IsCollisionFreePlan`: a trajectory plan $P$ is free of vertex, edge,
and intermediate conflicts if and only if at every time step $t$ the vehicle positions are pairwise
distinct (`Function.Injective (fun i ↦ P i t)`) and no vehicle $i$ ever steps at $t + 1$ into a
cell occupied at $t$ by another vehicle $j \ne i$ (`P i t.succ ≠ P j t.castSucc`). Note that edge
swaps are already subsumed by the cross-step avoidance condition `P i t.succ ≠ P j t.castSucc`,
while stationary vs moving cases partition `P i t.succ = P j t.castSucc` into vertex co-location at
$t + 1$ (Node Conflict II / stationary vertex conflict) and `HasIntermediateConflict`. -/
theorem isCollisionFreePlan_iff {N T : ℕ} (P : Fin N → Fin (T + 1) → ℕ × ℕ) :
    IsCollisionFreePlan P ↔
      (∀ t : Fin (T + 1), Function.Injective (fun i ↦ P i t)) ∧
        (∀ (i j : Fin N) (t : Fin T), i ≠ j → P i t.succ ≠ P j t.castSucc) := by
  rw [isCollisionFreePlan_def]
  constructor
  · rintro ⟨hV, _, hInt⟩
    refine ⟨?_, ?_⟩
    · intro t i j hij
      by_contra hne
      exact hV ⟨i, j, hne, t, hij⟩
    · intro i j t hij heq
      by_cases hj : P j t.succ = P j t.castSucc
      · exact hV ⟨i, j, hij, t.succ, heq.trans hj.symm⟩
      · exact hInt ⟨i, j, hij, t, heq, hj⟩
  · rintro ⟨hinj, hcross⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨i, j, hij, t, heq⟩
      exact hij (hinj t heq)
    · rintro ⟨i, j, hij, t, heq1, _⟩
      exact hcross i j t hij heq1
    · rintro ⟨i, j, hij, t, heq1, _⟩
      exact hcross i j t hij heq1

/-- A trajectory plan $P$ is a feasible collision-free plan for `(primary, target, σ)` if it
moves orthogonally at every step, avoids all conflicts, and realizes the assignment endpoints. -/
def IsFeasibleCollisionFreePlan {N T : ℕ} (primary target : Fin N → ℕ × ℕ)
    (σ : Equiv.Perm (Fin N)) (P : Fin N → Fin (T + 1) → ℕ × ℕ) : Prop :=
  IsOrthogonalPlan P ∧ IsCollisionFreePlan P ∧ RealizesAssignment primary target σ P

/-- Unfolding equivalence for `IsFeasibleCollisionFreePlan`. -/
theorem isFeasibleCollisionFreePlan_def {N T : ℕ} (primary target : Fin N → ℕ × ℕ)
    (σ : Equiv.Perm (Fin N)) (P : Fin N → Fin (T + 1) → ℕ × ℕ) :
    IsFeasibleCollisionFreePlan primary target σ P ↔
      IsOrthogonalPlan P ∧ IsCollisionFreePlan P ∧ RealizesAssignment primary target σ P :=
  Iff.rfl

/-- Existence of any collision-free plan realizing `(primary, target, σ)` requires the initial
vehicle positions `primary` to be pairwise distinct. -/
theorem IsFeasibleCollisionFreePlan.injective_primary {N T : ℕ}
    {primary target : Fin N → ℕ × ℕ} {σ : Equiv.Perm (Fin N)}
    {P : Fin N → Fin (T + 1) → ℕ × ℕ} (hP : IsFeasibleCollisionFreePlan primary target σ P) :
    Function.Injective primary := by
  have hinj := ((isCollisionFreePlan_iff P).mp hP.2.1).1 0
  intro i j hij
  apply hinj
  dsimp only
  rw [hP.2.2.1 i, hP.2.2.1 j, hij]

/-- Existence of any collision-free plan realizing `(primary, target, σ)` requires the target
positions `target` to be pairwise distinct. -/
theorem IsFeasibleCollisionFreePlan.injective_target {N T : ℕ}
    {primary target : Fin N → ℕ × ℕ} {σ : Equiv.Perm (Fin N)}
    {P : Fin N → Fin (T + 1) → ℕ × ℕ} (hP : IsFeasibleCollisionFreePlan primary target σ P) :
    Function.Injective target := by
  have hinj := ((isCollisionFreePlan_iff P).mp hP.2.1).1 (Fin.last T)
  intro j₁ j₂ hj
  have hσ : σ.symm j₁ = σ.symm j₂ := by
    apply hinj
    dsimp only
    rw [hP.2.2.2 (σ.symm j₁), hP.2.2.2 (σ.symm j₂), σ.apply_symm_apply, σ.apply_symm_apply, hj]
  simpa using congr_arg σ hσ

end ConflictTypes

/-! ### Path-cost functional and Euclidean triangle-inequality lower bound -/

section PathCost

/-- Single-vehicle cumulative Euclidean path length $\sum_{t = 0}^{T - 1} d(p_t, p_{t + 1})$ over
$T$ discrete steps in $\mathbb{N} \times \mathbb{N}$. -/
noncomputable def vehiclePathCost {T : ℕ} (p : Fin (T + 1) → ℕ × ℕ) : ℝ :=
  ∑ t : Fin T, euclideanDistGrid (p t.castSucc) (p t.succ)

/-- Unfolding identity for `vehiclePathCost`. -/
theorem vehiclePathCost_def {T : ℕ} (p : Fin (T + 1) → ℕ × ℕ) :
    vehiclePathCost p = ∑ t : Fin T, euclideanDistGrid (p t.castSucc) (p t.succ) :=
  rfl

@[simp, grind =]
theorem vehiclePathCost_zero (p : Fin 1 → ℕ × ℕ) :
    vehiclePathCost p = 0 := by
  simp [vehiclePathCost]

/-- Every single-vehicle cumulative path cost is nonnegative. -/
theorem vehiclePathCost_nonneg {T : ℕ} (p : Fin (T + 1) → ℕ × ℕ) :
    0 ≤ vehiclePathCost p :=
  Finset.sum_nonneg fun t _ ↦ euclideanDistGrid_nonneg (p t.castSucc) (p t.succ)

/-- Endpoint lower bound via the Euclidean triangle inequality: the straight-line Euclidean
distance between $p_0$ and $p_T$ never exceeds the cumulative step cost `vehiclePathCost p`. -/
theorem euclideanDistGrid_le_vehiclePathCost {T : ℕ} (p : Fin (T + 1) → ℕ × ℕ) :
    euclideanDistGrid (p 0) (p (Fin.last T)) ≤ vehiclePathCost p := by
  induction T with
  | zero =>
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    rw [h0, euclideanDistGrid_self, vehiclePathCost_zero]
  | succ T ih =>
    rw [vehiclePathCost_def, Fin.sum_univ_castSucc]
    let p' : Fin (T + 1) → ℕ × ℕ := fun s ↦ p s.castSucc
    have hp0 : p' 0 = p 0 := rfl
    have hplast : p' (Fin.last T) = p (Fin.last T).castSucc := rfl
    have hsum :
        (∑ t : Fin T, euclideanDistGrid (p t.castSucc.castSucc) (p t.castSucc.succ)) =
          vehiclePathCost p' := by
      rw [vehiclePathCost_def]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hsucc : t.succ.castSucc = t.castSucc.succ := by
        ext
        simp
      rw [← hsucc]
    have hlast_succ : (Fin.last T).succ = Fin.last (T + 1) := by
      ext
      simp
    rw [hsum, hlast_succ]
    have htri := euclideanDistGrid_triangle (p 0) (p (Fin.last T).castSucc) (p (Fin.last (T + 1)))
    have hih := ih p'
    rw [hp0, hplast] at hih
    linarith

/-- Preference-weighted multi-vehicle plan cost
$C'(P) = \sum_{i = 1}^N \mathrm{vehiclePathCost}(P_i) \cdot L_{i, \sigma(i)}$ associated with
preference matrix $L$, assignment $\sigma$, and trajectory plan $P$. -/
noncomputable def planCost {N T : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N))
    (P : Fin N → Fin (T + 1) → ℕ × ℕ) : ℝ :=
  ∑ i : Fin N, vehiclePathCost (P i) * L i (σ i)

/-- Unfolding identity for `planCost`. -/
theorem planCost_def {N T : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N))
    (P : Fin N → Fin (T + 1) → ℕ × ℕ) :
    planCost L σ P = ∑ i : Fin N, vehiclePathCost (P i) * L i (σ i) :=
  rfl

/-- `planCost` is nonnegative whenever $L$ has nonnegative entries. -/
theorem planCost_nonneg {N T : ℕ} {L : Matrix (Fin N) (Fin N) ℝ} (hL : ∀ i j, 0 ≤ L i j)
    (σ : Equiv.Perm (Fin N)) (P : Fin N → Fin (T + 1) → ℕ × ℕ) :
    0 ≤ planCost L σ P :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (vehiclePathCost_nonneg (P i)) (hL i (σ i))

/-- On any lane-permitted assignment $\sigma$, `planCost` with `preferenceMatrix permitted M`
reduces to the unweighted sum of vehicle path lengths $\sum_i \mathrm{vehiclePathCost}(P_i)$. -/
theorem planCost_preferenceMatrix_of_permitted {N T : ℕ}
    (permitted : Fin N → Fin N → Prop) [DecidableRel permitted] (M : ℝ)
    {σ : Equiv.Perm (Fin N)} (hσ : ∀ i, permitted i (σ i))
    (P : Fin N → Fin (T + 1) → ℕ × ℕ) :
    planCost (preferenceMatrix permitted M) σ P = ∑ i : Fin N, vehiclePathCost (P i) := by
  rw [planCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [preferenceMatrix_apply, ite_eq_left (hσ i), mul_one]

/-- Assignment-cost lower bound ($C_k \le C'_k$): for any preference matrix $L$ with nonnegative
entries and any trajectory plan $P$ realizing `(primary, target, σ)`, the assignment objective
`permAssignmentObjective (euclideanCostMatrix primary target) L σ` never exceeds
`planCost L σ P`. -/
theorem permAssignmentObjective_le_planCost {N T : ℕ} {primary target : Fin N → ℕ × ℕ}
    {L : Matrix (Fin N) (Fin N) ℝ} (hL : ∀ i j, 0 ≤ L i j) {σ : Equiv.Perm (Fin N)}
    {P : Fin N → Fin (T + 1) → ℕ × ℕ} (hP : RealizesAssignment primary target σ P) :
    permAssignmentObjective (euclideanCostMatrix primary target) L σ ≤ planCost L σ P := by
  rw [permAssignmentObjective_def, planCost_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [euclideanCostMatrix_apply, ← hP.1 i, ← hP.2 i]
  exact mul_le_mul_of_nonneg_right (euclideanDistGrid_le_vehiclePathCost (P i)) (hL i (σ i))

end PathCost

/-! ### Large-horizon collision-free path existence -/

section LargeHorizonExistence

private def waitPlan {N : ℕ} (D : ℕ) (pos : Fin N → ℕ × ℕ) : Fin N → Fin (D + 1) → ℕ × ℕ :=
  fun i _ ↦ pos i

private lemma isFeasibleCollisionFreePlan_waitPlan {N : ℕ} (D : ℕ) {pos : Fin N → ℕ × ℕ}
    (hpos : Function.Injective pos) :
    IsFeasibleCollisionFreePlan pos pos 1 (waitPlan D pos) := by
  refine ⟨fun _ _ ↦ isOrthogonalStep_self _, ?_, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  rw [isCollisionFreePlan_iff]
  exact ⟨fun _ ↦ hpos, fun _ _ _ hij heq ↦ hij (hpos heq)⟩

private def concatPlan {N T₁ T₂ : ℕ} (P₁ : Fin N → Fin (T₁ + 1) → ℕ × ℕ)
    (P₂ : Fin N → Fin (T₂ + 1) → ℕ × ℕ) : Fin N → Fin (T₁ + T₂ + 1) → ℕ × ℕ :=
  fun i s ↦
    if hs : s.1 ≤ T₁ then P₁ i ⟨s.1, Nat.lt_succ_of_le hs⟩
    else P₂ i ⟨s.1 - T₁, by omega⟩

private lemma concatPlan_eq_at {N T₁ T₂ : ℕ} {P₁ : Fin N → Fin (T₁ + 1) → ℕ × ℕ}
    {P₂ : Fin N → Fin (T₂ + 1) → ℕ × ℕ} (s : Fin (T₁ + T₂ + 1)) :
    (∃ s₁ : Fin (T₁ + 1), ∀ i, concatPlan P₁ P₂ i s = P₁ i s₁) ∨
      (∃ s₂ : Fin (T₂ + 1), ∀ i, concatPlan P₁ P₂ i s = P₂ i s₂) := by
  by_cases hs : s.1 ≤ T₁
  · exact Or.inl ⟨⟨s.1, Nat.lt_succ_of_le hs⟩, fun i ↦ dite_eq_left hs⟩
  · exact Or.inr ⟨⟨s.1 - T₁, by omega⟩, fun i ↦ dite_eq_right hs⟩

private lemma concatPlan_step_eq {N T₁ T₂ : ℕ} {P₁ : Fin N → Fin (T₁ + 1) → ℕ × ℕ}
    {P₂ : Fin N → Fin (T₂ + 1) → ℕ × ℕ} (hjoin : ∀ i, P₁ i (Fin.last T₁) = P₂ i 0)
    (t : Fin (T₁ + T₂)) :
    (∃ t₁ : Fin T₁, ∀ i,
        concatPlan P₁ P₂ i t.castSucc = P₁ i t₁.castSucc ∧
          concatPlan P₁ P₂ i t.succ = P₁ i t₁.succ) ∨
      (∃ t₂ : Fin T₂, ∀ i,
        concatPlan P₁ P₂ i t.castSucc = P₂ i t₂.castSucc ∧
          concatPlan P₁ P₂ i t.succ = P₂ i t₂.succ) := by
  by_cases ht : t.1 < T₁
  · refine Or.inl ⟨⟨t.1, ht⟩, fun i ↦ ⟨?_, ?_⟩⟩
    · simp [concatPlan, Nat.le_of_lt ht]
    · simp [concatPlan, ht]
  · refine Or.inr ⟨⟨t.1 - T₁, by omega⟩, fun i ↦ ⟨?_, ?_⟩⟩
    · rcases eq_or_lt_of_le (Nat.not_lt.mp ht) with heq | hgt
      · have hcs : (t.castSucc).1 ≤ T₁ := by simp only [Fin.val_castSucc]; omega
        have hlast : (⟨(t.castSucc).1, Nat.lt_succ_of_le hcs⟩ : Fin (T₁ + 1)) = Fin.last T₁ := by
          ext; simp [heq]
        have h0 : (⟨t.1 - T₁, by omega⟩ : Fin T₂).castSucc = 0 := by
          ext; simp [heq]
        rw [concatPlan, dite_eq_left hcs, hlast, hjoin i, h0]
      · have hncs : ¬ (t.castSucc).1 ≤ T₁ := by simp only [Fin.val_castSucc]; omega
        rw [concatPlan, dite_eq_right hncs]
        rfl
    · have hns : ¬ (t.succ).1 ≤ T₁ := by simp only [Fin.val_succ]; omega
      rw [concatPlan, dite_eq_right hns]
      congr 1
      ext
      simp only [Fin.val_succ]
      omega

private lemma isFeasibleCollisionFreePlan_concatPlan {N T₁ T₂ : ℕ}
    {pos₀ pos₁ pos₂ : Fin N → ℕ × ℕ} {σ : Equiv.Perm (Fin N)}
    {P₁ : Fin N → Fin (T₁ + 1) → ℕ × ℕ} {P₂ : Fin N → Fin (T₂ + 1) → ℕ × ℕ}
    (hP₁ : IsFeasibleCollisionFreePlan pos₀ pos₁ 1 P₁)
    (hP₂ : IsFeasibleCollisionFreePlan pos₁ pos₂ σ P₂) :
    IsFeasibleCollisionFreePlan pos₀ pos₂ σ (concatPlan P₁ P₂) := by
  have hjoin : ∀ i, P₁ i (Fin.last T₁) = P₂ i 0 := fun i ↦
    (hP₁.2.2.2 i).trans (hP₂.2.2.1 i).symm
  have hc₁ := (isCollisionFreePlan_iff P₁).mp hP₁.2.1
  have hc₂ := (isCollisionFreePlan_iff P₂).mp hP₂.2.1
  refine ⟨fun i t ↦ ?_, ?_, ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · rcases concatPlan_step_eq hjoin t with ⟨t₁, ht₁⟩ | ⟨t₂, ht₂⟩
    · rw [(ht₁ i).1, (ht₁ i).2]
      exact hP₁.1 i t₁
    · rw [(ht₂ i).1, (ht₂ i).2]
      exact hP₂.1 i t₂
  · rw [isCollisionFreePlan_iff]
    refine ⟨fun s ↦ ?_, fun i j t hij ↦ ?_⟩
    · rcases concatPlan_eq_at (P₁ := P₁) (P₂ := P₂) s with ⟨s₁, hs₁⟩ | ⟨s₂, hs₂⟩
      · intro a b hab
        apply hc₁.1 s₁
        dsimp only
        rwa [← hs₁ a, ← hs₁ b]
      · intro a b hab
        apply hc₂.1 s₂
        dsimp only
        rwa [← hs₂ a, ← hs₂ b]
    · rcases concatPlan_step_eq hjoin t with ⟨t₁, ht₁⟩ | ⟨t₂, ht₂⟩
      · rw [(ht₁ i).2, (ht₁ j).1]
        exact hc₁.2 i j t₁ hij
      · rw [(ht₂ i).2, (ht₂ j).1]
        exact hc₂.2 i j t₂ hij
  · simp [concatPlan, hP₁.2.2.1 i]
  · rcases eq_or_ne T₂ 0 with rfl | hT₂
    · have hle : (Fin.last (T₁ + 0)).1 ≤ T₁ := by simp
      rw [concatPlan, dite_eq_left hle]
      have hlast : (⟨(Fin.last (T₁ + 0)).1, Nat.lt_succ_of_le hle⟩ : Fin (T₁ + 1)) =
          Fin.last T₁ := by ext; simp
      rw [hlast, hjoin i]
      exact hP₂.2.2.2 i
    · have hnle : ¬ (Fin.last (T₁ + T₂)).1 ≤ T₁ := by simp; omega
      rw [concatPlan, dite_eq_right hnle]
      have hlast : (⟨(Fin.last (T₁ + T₂)).1 - T₁, by omega⟩ : Fin (T₂ + 1)) = Fin.last T₂ := by
        ext; simp
      rw [hlast, hP₂.2.2.2 i]

private def reversePlan {N T : ℕ} (P : Fin N → Fin (T + 1) → ℕ × ℕ) :
    Fin N → Fin (T + 1) → ℕ × ℕ :=
  fun i s ↦ P i s.rev

private lemma isFeasibleCollisionFreePlan_reversePlan {N T : ℕ}
    {pos₀ pos₁ : Fin N → ℕ × ℕ} {P : Fin N → Fin (T + 1) → ℕ × ℕ}
    (hP : IsFeasibleCollisionFreePlan pos₀ pos₁ 1 P) :
    IsFeasibleCollisionFreePlan pos₁ pos₀ 1 (reversePlan P) := by
  have hc := (isCollisionFreePlan_iff P).mp hP.2.1
  refine ⟨fun i t ↦ ?_, ?_, ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · simp only [reversePlan, Fin.rev_castSucc, Fin.rev_succ]
    exact (hP.1 i t.rev).symm
  · rw [isCollisionFreePlan_iff]
    refine ⟨fun s ↦ hc.1 s.rev, fun i j t hij ↦ ?_⟩
    simp only [reversePlan, Fin.rev_succ, Fin.rev_castSucc]
    exact Ne.symm (hc.2 j i t.rev hij.symm)
  · simp [reversePlan, hP.2.2.2 i]
  · simp [reversePlan, hP.2.2.1 i]

private def lWalk (x₀ y₀ x₁ y₁ : ℕ) : Fin ((x₁ - x₀) + (y₁ - y₀) + 1) → ℕ × ℕ :=
  fun s ↦
    if s.1 ≤ x₁ - x₀ then (x₀ + s.1, y₀)
    else (x₁, y₀ + (s.1 - (x₁ - x₀)))

private lemma lWalk_zero (x₀ y₀ x₁ y₁ : ℕ) :
    lWalk x₀ y₀ x₁ y₁ 0 = (x₀, y₀) := by
  simp [lWalk]

private lemma lWalk_last {x₀ y₀ x₁ y₁ : ℕ} (hy : y₀ < y₁) :
    lWalk x₀ y₀ x₁ y₁ (Fin.last ((x₁ - x₀) + (y₁ - y₀))) = (x₁, y₁) := by
  have hnle : ¬ ((x₁ - x₀) + (y₁ - y₀)) ≤ x₁ - x₀ := by omega
  simp only [lWalk, Fin.val_last]
  rw [ite_eq_right hnle]
  exact Prod.ext rfl (by omega)

private lemma lWalk_isOrthogonalStep {x₀ y₀ x₁ y₁ : ℕ} (hx : x₀ < x₁)
    (t : Fin ((x₁ - x₀) + (y₁ - y₀))) :
    IsOrthogonalStep (lWalk x₀ y₀ x₁ y₁ t.castSucc) (lWalk x₀ y₀ x₁ y₁ t.succ) := by
  rw [isOrthogonalStep_def, manhattanDistGrid_def]
  simp only [lWalk, Fin.val_castSucc, Fin.val_succ]
  by_cases h1 : t.1 + 1 ≤ x₁ - x₀
  · have h0 : t.1 ≤ x₁ - x₀ := by omega
    rw [ite_eq_left h0, ite_eq_left h1]
    dsimp only
    omega
  · by_cases h0 : t.1 ≤ x₁ - x₀
    · rw [ite_eq_left h0, ite_eq_right h1]
      dsimp only
      have hdx : x₀ + t.1 = x₁ := by omega
      have hdy : t.1 + 1 - (x₁ - x₀) = 1 := by omega
      rw [hdx, hdy]
      omega
    · rw [ite_eq_right h0, ite_eq_right h1]
      dsimp only
      omega

private lemma lWalk_succ_coords {x₀ y₀ x₁ y₁ : ℕ} (hx : x₀ < x₁)
    (t : Fin ((x₁ - x₀) + (y₁ - y₀))) :
    x₀ < (lWalk x₀ y₀ x₁ y₁ t.succ).1 ∧
      ((lWalk x₀ y₀ x₁ y₁ t.succ).2 = y₀ ∨ (lWalk x₀ y₀ x₁ y₁ t.succ).1 = x₁) := by
  simp only [lWalk, Fin.val_succ]
  split_ifs with h
  · exact ⟨by omega, Or.inl rfl⟩
  · exact ⟨hx, Or.inr rfl⟩

private def singleVehiclePlan {N S : ℕ} (pos : Fin N → ℕ × ℕ) (i₀ : Fin N)
    (w : Fin (S + 1) → ℕ × ℕ) : Fin N → Fin (S + 1) → ℕ × ℕ :=
  fun i s ↦ if i = i₀ then w s else pos i

private lemma isFeasibleCollisionFreePlan_singleVehiclePlan {N S : ℕ}
    {pos : Fin N → ℕ × ℕ} (hpos : Function.Injective pos) (i₀ : Fin N)
    {w : Fin (S + 1) → ℕ × ℕ} (hw0 : w 0 = pos i₀)
    (hw_step : ∀ t : Fin S, IsOrthogonalStep (w t.castSucc) (w t.succ))
    (hw_avoid : ∀ (t : Fin S) (j : Fin N), j ≠ i₀ → w t.succ ≠ pos j) :
    IsFeasibleCollisionFreePlan pos
      (fun i ↦ if i = i₀ then w (Fin.last S) else pos i) 1
      (singleVehiclePlan pos i₀ w) := by
  have hzero_eq : ∀ i, singleVehiclePlan pos i₀ w i 0 = pos i := fun i ↦ by
    simp only [singleVehiclePlan]
    split_ifs with hi
    · subst hi; exact hw0
    · rfl
  refine ⟨fun i t ↦ ?_, ?_, ⟨hzero_eq, fun i ↦ rfl⟩⟩
  · simp only [singleVehiclePlan]
    split_ifs
    · exact hw_step t
    · exact isOrthogonalStep_self (pos i)
  · rw [isCollisionFreePlan_iff]
    refine ⟨fun s ↦ ?_, fun a b t hab ↦ ?_⟩
    · induction s using Fin.induction with
      | zero =>
        intro a b heq
        apply hpos
        dsimp only at heq
        rwa [hzero_eq a, hzero_eq b] at heq
      | succ t _ =>
        intro a b heq
        simp only [singleVehiclePlan] at heq
        by_cases ha : a = i₀ <;> by_cases hb : b = i₀
        · exact ha.trans hb.symm
        · subst ha
          simp only [↓reduceIte, hb] at heq
          exact False.elim (hw_avoid t b hb heq)
        · subst hb
          simp only [ha, ↓reduceIte] at heq
          exact False.elim (hw_avoid t a ha heq.symm)
        · simp only [ha, hb, ↓reduceIte] at heq
          exact hpos heq
    · simp only [singleVehiclePlan]
      by_cases ha : a = i₀
      · subst ha
        simp only [↓reduceIte, hab.symm]
        exact hw_avoid t b hab.symm
      · by_cases hb : b = i₀
        · subst hb
          simp only [ha, ↓reduceIte]
          rcases Fin.eq_zero_or_eq_succ t.castSucc with h0 | ⟨r, hr⟩
          · rw [h0, hw0]
            exact fun heq ↦ ha (hpos heq)
          · rw [hr]
            exact Ne.symm (hw_avoid r a ha)
        · simp only [ha, hb, ↓reduceIte]
          exact fun heq ↦ hab (hpos heq)

private def stagePos {N : ℕ} (pos : Fin N → ℕ × ℕ) (B : ℕ) (moved : Finset (Fin N))
    (i : Fin N) : ℕ × ℕ :=
  if i ∈ moved then (B + i.1, B + i.1) else pos i

private lemma stagePos_injective {N : ℕ} {pos : Fin N → ℕ × ℕ} (hpos : Function.Injective pos)
    {B : ℕ} (hB : ∀ i, (pos i).1 < B ∧ (pos i).2 < B) (moved : Finset (Fin N)) :
    Function.Injective (stagePos pos B moved) := by
  intro a b hab
  simp only [stagePos] at hab
  by_cases ha : a ∈ moved <;> by_cases hb : b ∈ moved
  · simp only [ha, hb, ↓reduceIte, Prod.mk.injEq] at hab
    exact Fin.ext (by omega)
  · simp only [ha, hb, ↓reduceIte] at hab
    have hlt := (hB b).1
    have heq := congr_arg Prod.fst hab
    omega
  · simp only [ha, hb, ↓reduceIte] at hab
    have hlt := (hB a).1
    have heq := congr_arg Prod.fst hab
    omega
  · simp only [ha, hb, ↓reduceIte] at hab
    exact hpos hab

private lemma exists_unpack_list {N : ℕ} {pos : Fin N → ℕ × ℕ} (hpos : Function.Injective pos)
    {B : ℕ} (hB : ∀ i, (pos i).1 < B ∧ (pos i).2 < B) :
    ∀ (xs : List (Fin N)) (moved : Finset (Fin N)),
      xs.Nodup →
      xs.Pairwise (fun a b ↦ (pos b).1 ≤ (pos a).1) →
      (∀ i : Fin N, i ∈ moved ↔ i ∉ xs) →
      ∃ (T : ℕ) (P : Fin N → Fin (T + 1) → ℕ × ℕ),
        IsFeasibleCollisionFreePlan (stagePos pos B moved) (fun i ↦ (B + i.1, B + i.1)) 1 P
  | [], moved, _, _, hcompl => by
    have hstage : stagePos pos B moved = fun i ↦ (B + i.1, B + i.1) := by
      funext i
      simp [stagePos, (hcompl i).mpr (List.not_mem_nil)]
    rw [hstage]
    exact ⟨0, waitPlan 0 (fun i ↦ (B + i.1, B + i.1)),
      isFeasibleCollisionFreePlan_waitPlan 0 (fun a b hab ↦ Fin.ext (by
        have h1 := congr_arg Prod.fst hab; omega))⟩
  | i₀ :: rest, moved, hnodup, hpw, hcompl => by
    obtain ⟨hi₀_not_rest, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hi₀_ge, hrest_pw⟩ := List.pairwise_cons.mp hpw
    have hi₀_not_moved : i₀ ∉ moved := fun hm ↦ (hcompl i₀).mp hm List.mem_cons_self
    have hcur_i₀ : stagePos pos B moved i₀ = pos i₀ := by simp [stagePos, hi₀_not_moved]
    have hx : (pos i₀).1 < B + i₀.1 := by have := (hB i₀).1; omega
    have hy : (pos i₀).2 < B + i₀.1 := by have := (hB i₀).2; omega
    have hw0 :
        lWalk (pos i₀).1 (pos i₀).2 (B + i₀.1) (B + i₀.1) 0 = stagePos pos B moved i₀ :=
      (lWalk_zero _ _ _ _).trans hcur_i₀.symm
    have hw_avoid :
        ∀ (t : Fin ((B + i₀.1 - (pos i₀).1) + (B + i₀.1 - (pos i₀).2))) (j : Fin N),
          j ≠ i₀ →
            lWalk (pos i₀).1 (pos i₀).2 (B + i₀.1) (B + i₀.1) t.succ ≠
              stagePos pos B moved j := by
      intro t j hj heq
      have hwc := lWalk_succ_coords (y₀ := (pos i₀).2) (y₁ := B + i₀.1) hx t
      by_cases hjm : j ∈ moved
      · simp only [stagePos, hjm, ↓reduceIte] at heq
        rcases hwc.2 with hy_eq | hx_eq
        · have h2 := congr_arg Prod.snd heq
          dsimp only at h2
          have := (hB i₀).2
          omega
        · have h1 := congr_arg Prod.fst heq
          dsimp only at h1
          exact hj (Fin.ext (by omega)).symm
      · have hj_mem_cons : j ∈ i₀ :: rest := by
          by_contra hnc
          exact hjm ((hcompl j).mpr hnc)
        have hj_rest : j ∈ rest := (List.mem_cons.mp hj_mem_cons).resolve_left hj
        have hle : (pos j).1 ≤ (pos i₀).1 := hi₀_ge j hj_rest
        simp only [stagePos, hjm, ↓reduceIte] at heq
        have h1 := congr_arg Prod.fst heq
        omega
    have hstep1 := isFeasibleCollisionFreePlan_singleVehiclePlan
      (stagePos_injective hpos hB moved) i₀ hw0 (fun t ↦ lWalk_isOrthogonalStep hx t) hw_avoid
    have hnext_eq :
        (fun i ↦
          if i = i₀ then
            lWalk (pos i₀).1 (pos i₀).2 (B + i₀.1) (B + i₀.1) (Fin.last _)
          else stagePos pos B moved i) =
          stagePos pos B (insert i₀ moved) := by
      funext i
      by_cases hi : i = i₀
      · subst hi
        simp [lWalk_last hy, stagePos]
      · simp [stagePos, hi]
    rw [hnext_eq] at hstep1
    have hcompl' : ∀ i : Fin N, i ∈ insert i₀ moved ↔ i ∉ rest := by
      intro i
      rw [Finset.mem_insert, hcompl i, List.mem_cons, not_or]
      constructor
      · rintro (rfl | ⟨_, hnr⟩)
        · exact hi₀_not_rest
        · exact hnr
      · intro hnr
        by_cases hi : i = i₀
        · exact Or.inl hi
        · exact Or.inr ⟨hi, hnr⟩
    obtain ⟨T₂, P₂, hP₂⟩ :=
      exists_unpack_list hpos hB rest (insert i₀ moved) hrest_nodup hrest_pw hcompl'
    exact ⟨_, concatPlan _ P₂, isFeasibleCollisionFreePlan_concatPlan hstep1 hP₂⟩

private lemma exists_unpack_to_staging {N : ℕ} {pos : Fin N → ℕ × ℕ}
    (hpos : Function.Injective pos) {B : ℕ} (hB : ∀ i, (pos i).1 < B ∧ (pos i).2 < B) :
    ∃ (T : ℕ) (P : Fin N → Fin (T + 1) → ℕ × ℕ),
      IsFeasibleCollisionFreePlan pos (fun i ↦ (B + i.1, B + i.1)) 1 P := by
  let leBool : Fin N → Fin N → Bool := fun a b ↦ decide ((pos b).1 ≤ (pos a).1)
  let order : List (Fin N) := (Finset.univ : Finset (Fin N)).toList.mergeSort leBool
  have hnodup : order.Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr Finset.univ.nodup_toList
  have hmem : ∀ i : Fin N, i ∈ order := fun i ↦
    (List.mergeSort_perm _ _).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ i))
  have htrans : ∀ a b c, leBool a b = true → leBool b c = true → leBool a c = true := by
    intro a b c hab hbc
    simp only [leBool, decide_eq_true_eq] at hab hbc ⊢
    exact hbc.trans hab
  have htotal : ∀ a b, (leBool a b || leBool b a) = true := by
    intro a b
    simp only [leBool, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  have hpw : order.Pairwise (fun a b ↦ (pos b).1 ≤ (pos a).1) :=
    (List.pairwise_mergeSort htrans htotal _).imp (by simp [leBool])
  have hcompl : ∀ i : Fin N, i ∈ (∅ : Finset (Fin N)) ↔ i ∉ order := fun i ↦ by
    simp [hmem i]
  have hstage0 : stagePos pos B ∅ = pos := by
    ext i <;> simp [stagePos]
  obtain ⟨T, P, hP⟩ := exists_unpack_list hpos hB order ∅ hnodup hpw hcompl
  rw [hstage0] at hP
  exact ⟨T, P, hP⟩

private lemma cast_isFeasibleCollisionFreePlan {N T₁ T₂ : ℕ} (hT : T₁ = T₂)
    {primary target : Fin N → ℕ × ℕ} {σ : Equiv.Perm (Fin N)}
    {P : Fin N → Fin (T₁ + 1) → ℕ × ℕ}
    (hP : IsFeasibleCollisionFreePlan primary target σ P) :
    ∃ P' : Fin N → Fin (T₂ + 1) → ℕ × ℕ,
      IsFeasibleCollisionFreePlan primary target σ P' := by
  subst hT
  exact ⟨P, hP⟩

/-- Large-horizon collision-free path existence: for any number of vehicles $N$, any pairwise
distinct initial grid positions `primary`, any pairwise distinct target grid positions `target`,
and any vehicle-target bijection $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,N)$, there exists a finite
threshold $T_0 \in \mathbb{N}$ such that for every horizon $T \ge T_0$, a collision-free orthogonal
trajectory plan realizing `(primary, target, σ)` exists. -/
theorem exists_isFeasibleCollisionFreePlan_of_injective {N : ℕ}
    {primary target : Fin N → ℕ × ℕ} (hprim : Function.Injective primary)
    (htarg : Function.Injective target) (σ : Equiv.Perm (Fin N)) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∃ P : Fin N → Fin (T + 1) → ℕ × ℕ, IsFeasibleCollisionFreePlan primary target σ P := by
  let dest : Fin N → ℕ × ℕ := fun i ↦ target (σ i)
  have hdest : Function.Injective dest := htarg.comp σ.injective
  let term : Fin N → ℕ := fun i ↦ (primary i).1 + (primary i).2 + (dest i).1 + (dest i).2
  let B : ℕ := 1 + ∑ i : Fin N, term i
  have hle_sum : ∀ i : Fin N, term i ≤ ∑ j : Fin N, term j := fun i ↦
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hB_prim : ∀ i : Fin N, (primary i).1 < B ∧ (primary i).2 < B := fun i ↦ by
    have h := hle_sum i
    dsimp only [B, term] at h ⊢
    omega
  have hB_dest : ∀ i : Fin N, (dest i).1 < B ∧ (dest i).2 < B := fun i ↦ by
    have h := hle_sum i
    dsimp only [B, term] at h ⊢
    omega
  obtain ⟨T₁, P₁, hP₁⟩ := exists_unpack_to_staging hprim hB_prim
  obtain ⟨T₂, Q₂, hQ₂⟩ := exists_unpack_to_staging hdest hB_dest
  have hP₂_rev : IsFeasibleCollisionFreePlan (fun i ↦ (B + i.1, B + i.1)) target σ
      (reversePlan Q₂) := by
    have hr := isFeasibleCollisionFreePlan_reversePlan hQ₂
    exact ⟨hr.1, hr.2.1, hr.2.2⟩
  let P₀ := concatPlan P₁ (reversePlan Q₂)
  have hP₀ : IsFeasibleCollisionFreePlan primary target σ P₀ :=
    isFeasibleCollisionFreePlan_concatPlan hP₁ hP₂_rev
  refine ⟨T₁ + T₂, fun T hT ↦ ?_⟩
  have hwait : IsFeasibleCollisionFreePlan dest target σ (waitPlan (T - (T₁ + T₂)) dest) := by
    have hw := isFeasibleCollisionFreePlan_waitPlan (T - (T₁ + T₂)) hdest
    exact ⟨hw.1, hw.2.1, hw.2.2⟩
  have hP₀' : IsFeasibleCollisionFreePlan primary dest 1 P₀ :=
    ⟨hP₀.1, hP₀.2.1, hP₀.2.2⟩
  have hpad := isFeasibleCollisionFreePlan_concatPlan hP₀' hwait
  exact cast_isFeasibleCollisionFreePlan (Nat.add_sub_of_le hT) hpad

end LargeHorizonExistence

/-! ### Finite attainment and global optimality of iterative branch-and-bound -/

section IterativeBranchAndBound

/-- For any fixed group size $N$, time horizon $T$, initial positions `primary`, target positions
`target`, and bijection $\sigma$, the set of feasible collision-free orthogonal trajectory plans is
finite. -/
theorem finite_isFeasibleCollisionFreePlan {N T : ℕ} (primary target : Fin N → ℕ × ℕ)
    (σ : Equiv.Perm (Fin N)) :
    {P : Fin N → Fin (T + 1) → ℕ × ℕ |
      IsFeasibleCollisionFreePlan primary target σ P}.Finite := by
  let bound : ℕ := (∑ i : Fin N, ((primary i).1 + (primary i).2)) + T + 1
  have hbound : ∀ {P : Fin N → Fin (T + 1) → ℕ × ℕ},
      IsFeasibleCollisionFreePlan primary target σ P →
      ∀ (i : Fin N) (s : Fin (T + 1)), (P i s).1 < bound ∧ (P i s).2 < bound := by
    intro P hP i s
    have hc := coord_le_add_time_of_isOrthogonalPlan hP.1 i s
    rw [hP.2.2.1 i] at hc
    have hle : (primary i).1 + (primary i).2 ≤ ∑ j : Fin N, ((primary j).1 + (primary j).2) :=
      Finset.single_le_sum (f := fun j ↦ (primary j).1 + (primary j).2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hs : s.1 ≤ T := Nat.le_of_lt_succ s.isLt
    dsimp only [bound]
    omega
  let embed :
      {P : Fin N → Fin (T + 1) → ℕ × ℕ | IsFeasibleCollisionFreePlan primary target σ P} →
        (Fin N → Fin (T + 1) → Fin bound × Fin bound) :=
    fun P i s ↦ (⟨(P.1 i s).1, (hbound P.2 i s).1⟩, ⟨(P.1 i s).2, (hbound P.2 i s).2⟩)
  have hembed : Function.Injective embed := fun P₁ P₂ heq ↦
    Subtype.ext <| funext fun i ↦ funext fun s ↦ Prod.ext
      (congr_arg Fin.val (congr_arg Prod.fst (congr_fun (congr_fun heq i) s)))
      (congr_arg Fin.val (congr_arg Prod.snd (congr_fun (congr_fun heq i) s)))
  have hfin : Finite {P : Fin N → Fin (T + 1) → ℕ × ℕ |
      IsFeasibleCollisionFreePlan primary target σ P} :=
    Finite.of_injective embed hembed
  exact Set.toFinite _

/-- A trajectory plan `P_opt` is cost-optimal for a fixed assignment $\sigma$ if it is a feasible
collision-free plan realizing `(primary, target, σ)` and achieves minimum `planCost L σ` among all
such plans. -/
def IsOptimalPlanForAssignment {N T : ℕ} (primary target : Fin N → ℕ × ℕ)
    (L : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N))
    (P_opt : Fin N → Fin (T + 1) → ℕ × ℕ) : Prop :=
  IsFeasibleCollisionFreePlan primary target σ P_opt ∧
    ∀ P : Fin N → Fin (T + 1) → ℕ × ℕ,
      IsFeasibleCollisionFreePlan primary target σ P →
        planCost L σ P_opt ≤ planCost L σ P

/-- Unfolding equivalence for `IsOptimalPlanForAssignment`. -/
theorem isOptimalPlanForAssignment_def {N T : ℕ} (primary target : Fin N → ℕ × ℕ)
    (L : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N))
    (P_opt : Fin N → Fin (T + 1) → ℕ × ℕ) :
    IsOptimalPlanForAssignment primary target L σ P_opt ↔
      IsFeasibleCollisionFreePlan primary target σ P_opt ∧
        ∀ P : Fin N → Fin (T + 1) → ℕ × ℕ,
          IsFeasibleCollisionFreePlan primary target σ P →
            planCost L σ P_opt ≤ planCost L σ P :=
  Iff.rfl

/-- Whenever at least one feasible collision-free plan realizing `(primary, target, σ)` exists at
horizon $T$, a cost-minimal collision-free plan `P_opt` exists. -/
theorem exists_isOptimalPlanForAssignment {N T : ℕ} {primary target : Fin N → ℕ × ℕ}
    (L : Matrix (Fin N) (Fin N) ℝ) {σ : Equiv.Perm (Fin N)}
    (hex : ∃ P : Fin N → Fin (T + 1) → ℕ × ℕ, IsFeasibleCollisionFreePlan primary target σ P) :
    ∃ P_opt : Fin N → Fin (T + 1) → ℕ × ℕ,
      IsOptimalPlanForAssignment primary target L σ P_opt := by
  have hfin := finite_isFeasibleCollisionFreePlan (T := T) primary target σ
  obtain ⟨P₀, hP₀⟩ := hex
  have hne : hfin.toFinset.Nonempty := ⟨P₀, hfin.mem_toFinset.mpr hP₀⟩
  obtain ⟨P_opt, hmem, hmin⟩ := Finset.exists_min_image hfin.toFinset (planCost L σ) hne
  exact ⟨P_opt, hfin.mem_toFinset.mp hmem, fun P hP ↦ hmin P (hfin.mem_toFinset.mpr hP)⟩

/-- Global optimality of iterative assignment and collision-free path planning: let
`assigns = rankedAssignments (euclideanCostMatrix primary target) L` with entrywise nonnegative
preference matrix $L$, and suppose after exploring the first $k$ ranked assignments (`iBest : Fin k`
and $k \le N!$) the incumbent plan `PBest` for `assigns[iBest]` is feasible, achieves no greater
`planCost` than any feasible collision-free plan on the explored prefix `0 .. k - 1`, and satisfies
the branch-and-bound stopping condition `planCost L assigns[iBest] PBest ≤ C(assigns[k])` whenever
$k < N!$. Then `PBest` is a feasible collision-free plan that minimizes `planCost` globally over
every vehicle-target permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,N)$ and every feasible
collision-free plan $P$. -/
theorem iterative_branchAndBound_global_optimal {N T : ℕ} {primary target : Fin N → ℕ × ℕ}
    {L : Matrix (Fin N) (Fin N) ℝ} (hL : ∀ i j, 0 ≤ L i j) {k : ℕ}
    (hk_le : k ≤ (rankedAssignments (euclideanCostMatrix primary target) L).length)
    {iBest : Fin k} {PBest : Fin N → Fin (T + 1) → ℕ × ℕ}
    (hfeas : IsFeasibleCollisionFreePlan primary target
      (rankedAssignments (euclideanCostMatrix primary target) L)[iBest.1] PBest)
    (hprefix : ∀ (r : Fin k) (P : Fin N → Fin (T + 1) → ℕ × ℕ),
      IsFeasibleCollisionFreePlan primary target
        (rankedAssignments (euclideanCostMatrix primary target) L)[r.1] P →
      planCost L (rankedAssignments (euclideanCostMatrix primary target) L)[iBest.1] PBest ≤
        planCost L (rankedAssignments (euclideanCostMatrix primary target) L)[r.1] P)
    (hstop : ∀ hk : k < (rankedAssignments (euclideanCostMatrix primary target) L).length,
      planCost L (rankedAssignments (euclideanCostMatrix primary target) L)[iBest.1] PBest ≤
        permAssignmentObjective (euclideanCostMatrix primary target) L
          ((rankedAssignments (euclideanCostMatrix primary target) L)[k]'hk)) :
    IsFeasibleCollisionFreePlan primary target
        (rankedAssignments (euclideanCostMatrix primary target) L)[iBest.1] PBest ∧
      ∀ (σ : Equiv.Perm (Fin N)) (P : Fin N → Fin (T + 1) → ℕ × ℕ),
        IsFeasibleCollisionFreePlan primary target σ P →
        planCost L (rankedAssignments (euclideanCostMatrix primary target) L)[iBest.1] PBest ≤
          planCost L σ P := by
  refine ⟨hfeas, fun σ P hP ↦ ?_⟩
  set C := euclideanCostMatrix primary target
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_rankedAssignments C L σ)
  by_cases hjk : j < k
  · exact hprefix ⟨j, hjk⟩ P hP
  · have hkj : k ≤ j := Nat.not_lt.mp hjk
    have hk_lt : k < (rankedAssignments C L).length := lt_of_le_of_lt hkj hj
    calc
      planCost L (rankedAssignments C L)[iBest.1] PBest
          ≤ permAssignmentObjective C L ((rankedAssignments C L)[k]'hk_lt) := hstop hk_lt
      _ ≤ permAssignmentObjective C L (rankedAssignments C L)[j] :=
          permAssignmentObjective_rankedAssignments_le_of_le C L hkj hj
      _ ≤ planCost L (rankedAssignments C L)[j] P :=
          permAssignmentObjective_le_planCost hL hP.2.2

/-- Strict-inequality stopping corollary: when $k < N!$ and the next ranked assignment cost
strictly exceeds the incumbent best path cost (`C(assigns[k]) > planCost L assigns[iBest] PBest`),
`PBest` is feasible and globally optimal over all assignments and collision-free plans. -/
theorem iterative_branchAndBound_global_optimal_of_strict_gt {N T : ℕ}
    {primary target : Fin N → ℕ × ℕ} {L : Matrix (Fin N) (Fin N) ℝ} (hL : ∀ i j, 0 ≤ L i j)
    {k : ℕ} (hk : k < (rankedAssignments (euclideanCostMatrix primary target) L).length)
    {iBest : Fin k} {PBest : Fin N → Fin (T + 1) → ℕ × ℕ}
    (hfeas : IsFeasibleCollisionFreePlan primary target
      (rankedAssignments (euclideanCostMatrix primary target) L)[iBest.1] PBest)
    (hprefix : ∀ (r : Fin k) (P : Fin N → Fin (T + 1) → ℕ × ℕ),
      IsFeasibleCollisionFreePlan primary target
        (rankedAssignments (euclideanCostMatrix primary target) L)[r.1] P →
      planCost L (rankedAssignments (euclideanCostMatrix primary target) L)[iBest.1] PBest ≤
        planCost L (rankedAssignments (euclideanCostMatrix primary target) L)[r.1] P)
    (hstop : planCost L (rankedAssignments (euclideanCostMatrix primary target) L)[iBest.1] PBest <
      permAssignmentObjective (euclideanCostMatrix primary target) L
        ((rankedAssignments (euclideanCostMatrix primary target) L)[k]'hk)) :
    IsFeasibleCollisionFreePlan primary target
        (rankedAssignments (euclideanCostMatrix primary target) L)[iBest.1] PBest ∧
      ∀ (σ : Equiv.Perm (Fin N)) (P : Fin N → Fin (T + 1) → ℕ × ℕ),
        IsFeasibleCollisionFreePlan primary target σ P →
        planCost L (rankedAssignments (euclideanCostMatrix primary target) L)[iBest.1] PBest ≤
          planCost L σ P :=
  iterative_branchAndBound_global_optimal hL hk.le hfeas hprefix (fun _ ↦ hstop.le)

/-- Concrete two-vehicle early-stopping witness: on a two-vehicle grid instance with horizon
$T = 1$, the iterative procedure stops after evaluating only $k = 1 < 2!$ assignment because the
optimal collision-free plan $P_1$ for $A_1$ satisfies $C'(P_1) < C(A_2)$, certifying global
optimality over all permutations and collision-free plans without expanding $A_2$. -/
theorem exists_early_stopping_witness_two_vehicles :
    let primary : Fin 2 → ℕ × ℕ := fun i ↦ if i = 0 then (0, 0) else (0, 2)
    let target : Fin 2 → ℕ × ℕ := fun j ↦ if j = 0 then (0, 0) else (0, 2)
    let C := euclideanCostMatrix primary target
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    have hk : 1 < (rankedAssignments C L).length := by simp [Nat.factorial]
    ∃ P₁ : Fin 2 → Fin 2 → ℕ × ℕ,
      IsOptimalPlanForAssignment primary target L (rankedAssignments C L)[0] P₁ ∧
        planCost L (rankedAssignments C L)[0] P₁ <
          permAssignmentObjective C L ((rankedAssignments C L)[1]'hk) ∧
        ∀ (σ : Equiv.Perm (Fin 2)) (P : Fin 2 → Fin 2 → ℕ × ℕ),
          IsFeasibleCollisionFreePlan primary target σ P →
            planCost L (rankedAssignments C L)[0] P₁ ≤ planCost L σ P := by
  intro primary target C L hk
  have hprim_inj : Function.Injective primary := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [primary] at hab ⊢
  have h01_lt : permAssignmentObjective C L (rankedAssignments C L)[0] <
      permAssignmentObjective C L ((rankedAssignments C L)[1]'hk) :=
    erratum_sec3e_ranked_cost_strict_lt
  have hid_zero : permAssignmentObjective C L 1 = 0 := by
    rw [permAssignmentObjective_def]
    simp [C, L, primary, target]
  have hL_nn : ∀ i j, 0 ≤ L i j := fun _ _ ↦ by simp [L]
  have hs0_eq_one : (rankedAssignments C L)[0] = 1 := by
    by_contra hne
    have hmem := mem_rankedAssignments C L 1
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem
    have hj_ne_zero : j ≠ 0 := fun h0 ↦ hne (h0 ▸ hj_eq)
    have hj_ge_one : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj_ne_zero
    have hle := permAssignmentObjective_rankedAssignments_le_of_le C L hj_ge_one hj
    rw [hj_eq, hid_zero] at hle
    have hnn : (0 : ℝ) ≤ permAssignmentObjective C L (rankedAssignments C L)[0] :=
      permAssignmentObjective_nonneg (euclideanCostMatrix_nonneg primary target) hL_nn _
    linarith
  let P₁ : Fin 2 → Fin 2 → ℕ × ℕ := waitPlan 1 primary
  have hP₁_feas : IsFeasibleCollisionFreePlan primary target (rankedAssignments C L)[0] P₁ := by
    rw [hs0_eq_one]
    exact isFeasibleCollisionFreePlan_waitPlan 1 hprim_inj
  have hP₁_cost : planCost L (rankedAssignments C L)[0] P₁ = 0 := by
    rw [planCost_def]
    simp [P₁, waitPlan, vehiclePathCost_def]
  have hP₁_opt : IsOptimalPlanForAssignment primary target L (rankedAssignments C L)[0] P₁ := by
    refine ⟨hP₁_feas, fun P _ ↦ ?_⟩
    rw [hP₁_cost]
    exact planCost_nonneg hL_nn _ P
  have hstop : planCost L (rankedAssignments C L)[0] P₁ <
      permAssignmentObjective C L ((rankedAssignments C L)[1]'hk) := by
    have hs0_cost : permAssignmentObjective C L (rankedAssignments C L)[0] = 0 := by
      rw [hs0_eq_one, hid_zero]
    linarith
  refine ⟨P₁, hP₁_opt, hstop, ?_⟩
  exact (iterative_branchAndBound_global_optimal_of_strict_gt hL_nn hk
    (iBest := ⟨0, Nat.zero_lt_one⟩) hP₁_feas
    (fun r P hP ↦ by
      have hr0 : r = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      subst hr0
      exact hP₁_opt.2 P hP)
    hstop).2

private lemma euclideanDistGrid_split_le_vehiclePathCost {T : ℕ} (p : Fin (T + 1) → ℕ × ℕ)
    (s : Fin (T + 1)) :
    euclideanDistGrid (p 0) (p s) + euclideanDistGrid (p s) (p (Fin.last T)) ≤
      vehiclePathCost p := by
  induction T with
  | zero =>
    have hs0 : s = 0 := Fin.ext (Nat.lt_one_iff.mp s.isLt)
    have hl0 : Fin.last 0 = (0 : Fin 1) := rfl
    rw [hs0, hl0, euclideanDistGrid_self, add_zero, vehiclePathCost_zero]
  | succ T ih =>
    rcases Fin.eq_castSucc_or_eq_last s with ⟨s', rfl⟩ | rfl
    · rw [vehiclePathCost_def, Fin.sum_univ_castSucc]
      let p' : Fin (T + 1) → ℕ × ℕ := fun r ↦ p r.castSucc
      have hsum :
          (∑ t : Fin T, euclideanDistGrid (p t.castSucc.castSucc) (p t.castSucc.succ)) =
            vehiclePathCost p' := by
        rw [vehiclePathCost_def]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hsucc : t.succ.castSucc = t.castSucc.succ := by ext; simp
        rw [← hsucc]
      have hlast_succ : (Fin.last T).succ = Fin.last (T + 1) := by ext; simp
      rw [hsum, hlast_succ]
      have hih := ih p' s'
      have hp0 : p' 0 = p 0 := rfl
      have hps : p' s' = p s'.castSucc := rfl
      have hpl : p' (Fin.last T) = p (Fin.last T).castSucc := rfl
      rw [hp0, hps, hpl] at hih
      have htri :=
        euclideanDistGrid_triangle (p s'.castSucc) (p (Fin.last T).castSucc) (p (Fin.last (T + 1)))
      linarith
    · rw [euclideanDistGrid_self, add_zero]
      exact euclideanDistGrid_le_vehiclePathCost p

/-- Concrete two-vehicle detour witness showing strictness of the assignment-cost lower bound
($C_k < C'_k$): when two vehicles swap adjacent grid cells $(0, 0)$ and $(1, 0)$ under the identity
assignment, a feasible collision-free orthogonal plan exists at horizon $T = 3$, yet for **every**
horizon $T \in \mathbb{N}$ and **every** feasible collision-free plan $P$ realizing the assignment,
collision avoidance forces at least one vehicle outside $\{(0, 0), (1, 0)\}$ and strictly raises
`planCost` above `permAssignmentObjective`. -/
theorem exists_collision_detour_strictly_gt_assignment_cost :
    let primary : Fin 2 → ℕ × ℕ := fun i ↦ if i = 0 then (0, 0) else (1, 0)
    let target : Fin 2 → ℕ × ℕ := fun j ↦ if j = 0 then (1, 0) else (0, 0)
    let C := euclideanCostMatrix primary target
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    (∃ P₀ : Fin 2 → Fin 4 → ℕ × ℕ, IsFeasibleCollisionFreePlan primary target 1 P₀) ∧
      ∀ (T : ℕ) (P : Fin 2 → Fin (T + 1) → ℕ × ℕ),
        IsFeasibleCollisionFreePlan primary target 1 P →
          permAssignmentObjective C L 1 < planCost L 1 P := by
  intro primary target C L
  refine ⟨?_, ?_⟩
  · let P₀ : Fin 2 → Fin 4 → ℕ × ℕ := fun i s ↦
      if i = 0 then
        match s.1 with
        | 0 => (0, 0)
        | 1 => (0, 1)
        | 2 => (1, 1)
        | _ => (1, 0)
      else
        match s.1 with
        | 0 => (1, 0)
        | 1 => (1, 0)
        | _ => (0, 0)
    refine ⟨P₀, ⟨?_, ?_, ⟨?_, ?_⟩⟩⟩
    · intro i t
      rw [isOrthogonalStep_def]
      fin_cases i <;> fin_cases t <;> decide
    · rw [isCollisionFreePlan_iff]
      refine ⟨fun s a b hab ↦ ?_, fun a b t hab ↦ ?_⟩
      · fin_cases s <;> fin_cases a <;> fin_cases b <;> revert hab <;> decide
      · fin_cases a <;> fin_cases b <;> fin_cases t <;> revert hab <;> decide
    · intro i
      fin_cases i <;> decide
    · intro i
      fin_cases i <;> decide
  · intro T P hP
    have hc_eq : permAssignmentObjective C L 1 = 2 := by
      rw [permAssignmentObjective_def, Fin.sum_univ_two]
      have hd01 : euclideanDistGrid (0, 0) (1, 0) = 1 := by
        rw [euclideanDistGrid_of_isOrthogonalStep (by rw [isOrthogonalStep_def]; decide)]
        norm_num
      have hd10 : euclideanDistGrid (1, 0) (0, 0) = 1 := by
        rw [euclideanDistGrid_comm, hd01]
      simp [C, L, primary, target, hd01, hd10]
      norm_num
    have hex_outside : ∃ (i₀ : Fin 2) (s₀ : Fin (T + 1)),
        P i₀ s₀ ≠ (0, 0) ∧ P i₀ s₀ ≠ (1, 0) := by
      by_contra hall
      push Not at hall
      have hc := (isCollisionFreePlan_iff P).mp hP.2.1
      have hstay : ∀ s : Fin (T + 1), P 0 s = (0, 0) ∧ P 1 s = (1, 0) := by
        intro s
        induction s using Fin.induction with
        | zero =>
          exact ⟨hP.2.2.1 0, hP.2.2.1 1⟩
        | succ t ih =>
          have h0_ne : P 0 t.succ ≠ (1, 0) := by
            rw [← ih.2]
            exact hc.2 0 1 t (by decide)
          have h1_ne : P 1 t.succ ≠ (0, 0) := by
            rw [← ih.1]
            exact hc.2 1 0 t (by decide)
          have h0_eq : P 0 t.succ = (0, 0) := by
            by_contra h00
            exact h0_ne (hall 0 t.succ h00)
          have h1_eq : P 1 t.succ = (1, 0) := by
            by_contra h11
            exact absurd (hall 1 t.succ h1_ne) (by intro h; exact h11 h)
          exact ⟨h0_eq, h1_eq⟩
      have hlast0 := (hstay (Fin.last T)).1
      rw [hP.2.2.2 0] at hlast0
      exact absurd hlast0 (by decide)
    obtain ⟨i₀, s₀, hne00, hne10⟩ := hex_outside
    have hcost_eq : planCost L 1 P = vehiclePathCost (P 0) + vehiclePathCost (P 1) := by
      rw [planCost_def, Fin.sum_univ_two]
      simp [L]
    rw [hc_eq, hcost_eq]
    fin_cases i₀
    · have hsplit := euclideanDistGrid_split_le_vehiclePathCost (P 0) s₀
      rw [hP.2.2.1 0, hP.2.2.2 0] at hsplit
      simp only [primary, target, Equiv.Perm.coe_one, id_eq, ↓reduceIte] at hsplit hne00 hne10
      have hd1 : 1 ≤ euclideanDistGrid (0, 0) (P 0 s₀) :=
        one_le_euclideanDistGrid_of_ne hne00.symm
      have hd2 : 1 ≤ euclideanDistGrid (P 0 s₀) (1, 0) :=
        one_le_euclideanDistGrid_of_ne hne10
      have hv1 : 1 ≤ vehiclePathCost (P 1) := by
        have hle := euclideanDistGrid_le_vehiclePathCost (P 1)
        rw [hP.2.2.1 1, hP.2.2.2 1] at hle
        exact (one_le_euclideanDistGrid_of_ne (by decide)).trans hle
      linarith
    · have hsplit := euclideanDistGrid_split_le_vehiclePathCost (P 1) s₀
      rw [hP.2.2.1 1, hP.2.2.2 1] at hsplit
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [primary, target, Equiv.Perm.coe_one, id_eq, h10, ↓reduceIte] at hsplit
      have hd1 : 1 ≤ euclideanDistGrid (1, 0) (P 1 s₀) :=
        one_le_euclideanDistGrid_of_ne hne10.symm
      have hd2 : 1 ≤ euclideanDistGrid (P 1 s₀) (0, 0) :=
        one_le_euclideanDistGrid_of_ne hne00
      have hv0 : 1 ≤ vehiclePathCost (P 0) := by
        have hle := euclideanDistGrid_le_vehiclePathCost (P 0)
        rw [hP.2.2.1 0, hP.2.2.2 0] at hle
        exact (one_le_euclideanDistGrid_of_ne (by decide)).trans hle
      linarith

end IterativeBranchAndBound

end Papers.arxiv_2109_14175

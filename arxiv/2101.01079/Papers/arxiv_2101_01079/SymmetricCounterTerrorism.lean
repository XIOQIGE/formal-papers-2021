module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Chan Choi, "Counter-terrorism analysis
   using cooperative game theory", arXiv:2101.01079, https://arxiv.org/abs/2101.01079. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01079.BimatrixCooperative

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric Counter-Terrorism Bimatrix Game and Cooperative Solutions

This module formalizes Section 1 of Sung Chan Choi, *"Counter-terrorism analysis using
cooperative game theory"* (`arXiv:2101.01079`, lines 32–259), analyzing the symmetric
three-action counter-terrorism game between two countries (e.g., the US and the EU) with action
set `Fin 3` (`0` = Preempt, `1` = Status Quo, `2` = Deter):

- **Structural payoff model and bimatrix `\eqref{bimatrix}`** (`symActionPayoff`, `symMatA`,
  `symMatB`, `symBimatrixPayoff`): constructed directly from the paper's structural benefits and
  costs (`symPublicBenefit = 4`, `symPrivateCost = 6`, `symPrivateBenefit = 6`,
  `symPublicCost = 4`), reproducing the $3 \times 3$ payoff bimatrix
  $A = [[2, -2, -6], [4, 0, -4], [6, 2, -2]]$ and $B = A^\top$.
- **Non-cooperative Prisoner's Dilemma** (`strictlyDominatesOn_sym_deter`,
  `isNashEquilibrium_sym_iff`, `existsUnique_isNashEquilibrium_sym`,
  `sym_prisoners_dilemma_pareto_dominated`): Deter (`2`) strictly dominates Preempt (`0`) and
  Status Quo (`1`) for both players, making `(Deter, Deter)` the unique pure Nash equilibrium with
  payoff `(-2, -2)`, which is strictly Pareto-dominated by `(Status Quo, Status Quo)` (`(0, 0)`)
  and `(Preempt, Preempt)` (`(2, 2)`).
- **Section 1.1 Transferable-Utility (TU) solution** (`symMatA_sub_symMatB_eq`,
  `isSaddlePointOn_matrixBilinearPayoff_neg_sym_diff`, `tuDisagreement_sym_single_two`,
  `tuMaxSum_sym`, `tuMidpointSolution_sym`): the difference matrix $A - B$ has a saddle point at
  `(2, 2)` with value $\delta = 0$, threat point $D = (-2, -2)$, maximum joint surplus $\sigma = 4$
  at `(0, 0)`, and TU midpoint solution $\varphi^* = (2, 2)$ requiring no side payment.
- **Section 1.2 NTU Nash bargaining model and Figure 1** (`mem_ntuFeasibleSet_sym_iff`,
  `isParetoOptimalOn_ntuFeasibleSet_sym_iff`, `nashProduct_paretoLeft_le`,
  `nashProduct_paretoRight_le`, `isNashBargainingSol_ntuFeasibleSet_sym`,
  `nashBargainingSol_ntuFeasibleSet_sym`): characterizes the NTU feasible set as the rhombus
  $\{-6 \le u + 2v \le 6,\; -6 \le 2u + v \le 6\}$, describes its two Pareto boundary segments,
  maximizes $(u+2)(v+2)$ quadratically along both segments to obtain maximum $16$ at $(2, 2)$, and
  verifies `GameTheory.nashBargainingSol (ntuFeasibleSet symMatA symMatB) ![-2, -2] = ![2, 2]`.
- **Section 1.3 NTU $\lambda$-transfer solution**
  (`isSaddlePointOn_matrixBilinearPayoff_neg_lambdaTransfer_sym_diff`,
  `tuMaxSum_lambdaTransfer_sym_case1`, `tuMaxSum_lambdaTransfer_sym_case2`,
  `tuMaxSum_lambdaTransfer_sym_case3`, `lambdaTransferSolution_sym_mem_ntuFeasibleSet_iff`):
  establishes $\delta(\lambda) = -2\lambda + 2$, derives the three-piece formula for
  $\sigma(\lambda)$ and $\varphi(\lambda)$, proves Cases 1 and 3 miss the NTU feasible set, and
  proves $\varphi(\lambda) \in S \iff \lambda = 1$ with $\varphi(1) = (2, 2)$.

## Main declarations

- `Papers.arxiv_2101_01079.symActionPayoff`
- `Papers.arxiv_2101_01079.symMatA`
- `Papers.arxiv_2101_01079.symMatB`
- `Papers.arxiv_2101_01079.symBimatrixPayoff`
- `Papers.arxiv_2101_01079.strictlyDominatesOn_sym_deter`
- `Papers.arxiv_2101_01079.isNashEquilibrium_sym_iff`
- `Papers.arxiv_2101_01079.existsUnique_isNashEquilibrium_sym`
- `Papers.arxiv_2101_01079.symMatA_sub_symMatB_eq`
- `Papers.arxiv_2101_01079.isSaddlePointOn_matrixBilinearPayoff_neg_sym_diff`
- `Papers.arxiv_2101_01079.tuMaxSum_sym`
- `Papers.arxiv_2101_01079.tuMidpointSolution_sym`
- `Papers.arxiv_2101_01079.mem_ntuFeasibleSet_sym_iff`
- `Papers.arxiv_2101_01079.isParetoOptimalOn_ntuFeasibleSet_sym_iff`
- `Papers.arxiv_2101_01079.isNashBargainingSol_ntuFeasibleSet_sym`
- `Papers.arxiv_2101_01079.nashBargainingSol_ntuFeasibleSet_sym`
- `Papers.arxiv_2101_01079.isSaddlePointOn_matrixBilinearPayoff_neg_lambdaTransfer_sym_diff`
- `Papers.arxiv_2101_01079.lambdaTransferSolution_sym_mem_ntuFeasibleSet_iff`
- `Papers.arxiv_2101_01079.symmetric_cooperative_solutions_coincide`

## Source correspondence

- `main.tex` lines 38–64 (`\eqref{bimatrix}`, itemized payoff derivation, and Prisoner's Dilemma):
  `symActionPayoff`, `symMatA`, `symMatB`, `symBimatrixPayoff`, `strictlyDominatesOn_sym_deter`,
  `isNashEquilibrium_sym_iff`, `existsUnique_isNashEquilibrium_sym`,
  `sym_prisoners_dilemma_pareto_dominated`.
- `main.tex` lines 70–110 (`subsection{TU solution}`): `symMatA_sub_symMatB_eq`,
  `isSaddlePointOn_matrixBilinearPayoff_neg_sym_diff`, `tuDisagreement_sym_single_two`,
  `tuMaxSum_sym`, `tuMidpointSolution_sym`.
- `main.tex` lines 138–196 (`Figure \ref{feasible set}` and NTU Nash bargaining calculation):
  `mem_ntuFeasibleSet_sym_iff`, `isParetoOptimalOn_ntuFeasibleSet_sym_iff`,
  `nashProduct_paretoLeft_le`, `nashProduct_paretoRight_le`,
  `isNashBargainingSol_ntuFeasibleSet_sym`, `nashBargainingSol_ntuFeasibleSet_sym`.
- `main.tex` lines 200–258 (`subsection{NTU solution based on the lambda transfer approach}`):
  `isSaddlePointOn_matrixBilinearPayoff_neg_lambdaTransfer_sym_diff`,
  `tuMaxSum_lambdaTransfer_sym_case1`, `tuMaxSum_lambdaTransfer_sym_case2`,
  `tuMaxSum_lambdaTransfer_sym_case3`, `lambdaTransferSolution_sym_mem_ntuFeasibleSet_iff`,
  `symmetric_cooperative_solutions_coincide`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_01079

private lemma matrixBilinearPayoff_neg_eq {M N : Type*} [Fintype M] [Fintype N]
    (A : M → N → ℝ) (p : Convexity.StdSimplex ℝ M) (q : Convexity.StdSimplex ℝ N) :
    GameTheory.matrixBilinearPayoff (-A) p q = -GameTheory.matrixBilinearPayoff A p q := by
  simp [GameTheory.matrixBilinearPayoff_apply]

section SymmetricGameConstruction

/-- Public benefit (`4`) generated by a player choosing Preempt (`0`), enjoyed by both players. -/
def symPublicBenefit : ℝ := 4

/-- Private cost (`6`) incurred by a player who chooses Preempt (`0`). -/
def symPrivateCost : ℝ := 6

/-- Private benefit (`6`) gained by a player who chooses Deter (`2`). -/
def symPrivateBenefit : ℝ := 6

/-- Public deflection cost (`4`) imposed on both players by a player who chooses Deter (`2`). -/
def symPublicCost : ℝ := 4

/-- Public benefit emitted by action `a : Fin 3` (`4` for Preempt `0`, `0` otherwise). -/
def symActionPublicBenefit (a : Fin 3) : ℝ :=
  if a = 0 then symPublicBenefit else 0

/-- Private net payoff of action `a : Fin 3` (`-6` for Preempt `0`, `0` for Status Quo `1`, `6` for
Deter `2`). -/
def symActionPrivateNet (a : Fin 3) : ℝ :=
  if a = 0 then -symPrivateCost else if a = 2 then symPrivateBenefit else 0

/-- Public cost emitted by action `a : Fin 3` (`4` for Deter `2`, `0` otherwise). -/
def symActionPublicCost (a : Fin 3) : ℝ :=
  if a = 2 then symPublicCost else 0

/-- Structural pure-strategy payoff pair `(u₁(i, j), u₂(i, j))` in `\eqref{bimatrix}` built from
each player's public preemption benefit, private action payoff, and public deterrence cost. -/
def symActionPayoff (i j : Fin 3) : ℝ × ℝ :=
  (symActionPublicBenefit i + symActionPublicBenefit j + symActionPrivateNet i -
      symActionPublicCost i - symActionPublicCost j,
    symActionPublicBenefit i + symActionPublicBenefit j + symActionPrivateNet j -
      symActionPublicCost i - symActionPublicCost j)

/-- Definitional equality for `symActionPayoff`. -/
theorem symActionPayoff_def (i j : Fin 3) :
    symActionPayoff i j =
      (symActionPublicBenefit i + symActionPublicBenefit j + symActionPrivateNet i -
          symActionPublicCost i - symActionPublicCost j,
        symActionPublicBenefit i + symActionPublicBenefit j + symActionPrivateNet j -
          symActionPublicCost i - symActionPublicCost j) :=
  rfl

/-- Player 1's $3 \times 3$ payoff matrix $\bm{A}$ in `\eqref{bimatrix}`. -/
def symMatA (i j : Fin 3) : ℝ :=
  (symActionPayoff i j).1

/-- Definitional equality for `symMatA`. -/
theorem symMatA_def : symMatA = fun i j ↦ (symActionPayoff i j).1 :=
  rfl

/-- Entrywise evaluation of `symMatA`. -/
@[simp]
theorem symMatA_apply (i j : Fin 3) : symMatA i j = (symActionPayoff i j).1 :=
  rfl

/-- Player 2's $3 \times 3$ payoff matrix $\bm{B}$ in `\eqref{bimatrix}`. -/
def symMatB (i j : Fin 3) : ℝ :=
  (symActionPayoff i j).2

/-- Definitional equality for `symMatB`. -/
theorem symMatB_def : symMatB = fun i j ↦ (symActionPayoff i j).2 :=
  rfl

/-- Entrywise evaluation of `symMatB`. -/
@[simp]
theorem symMatB_apply (i j : Fin 3) : symMatB i j = (symActionPayoff i j).2 :=
  rfl

/-- Explicit matrix form of $\bm{A}$ matching `\eqref{bimatrix}`. -/
theorem symMatA_eq :
    symMatA = ![![2, -2, -6], ![4, 0, -4], ![6, 2, -2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symActionPayoff_def, symActionPublicBenefit, symActionPrivateNet, symActionPublicCost,
      symPublicBenefit, symPrivateCost, symPrivateBenefit, symPublicCost] <;>
    norm_num

/-- Explicit matrix form of $\bm{B}$ matching `\eqref{bimatrix}`. -/
theorem symMatB_eq :
    symMatB = ![![2, 4, 6], ![-2, 0, 2], ![-6, -4, -2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symActionPayoff_def, symActionPublicBenefit, symActionPrivateNet, symActionPublicCost,
      symPublicBenefit, symPrivateCost, symPrivateBenefit, symPublicCost] <;>
    norm_num

/-- Symmetry of the two-player counter-terrorism game: $\bm{B} = \bm{A}^\top$. -/
theorem symMatB_eq_transpose (i j : Fin 3) : symMatB i j = symMatA j i := by
  fin_cases i <;> fin_cases j <;> simp [symMatA_eq, symMatB_eq]

/-- Itemized payoff check from Section 1 (`main.tex` lines 48–62) for the symmetric and asymmetric
action pairs. -/
theorem symActionPayoff_cases :
    symActionPayoff 0 0 = (2, 2) ∧
      symActionPayoff 0 1 = (-2, 4) ∧
      symActionPayoff 0 2 = (-6, 6) ∧
      symActionPayoff 1 1 = (0, 0) ∧
      symActionPayoff 2 1 = (2, -4) ∧
      symActionPayoff 2 2 = (-2, -2) := by
  simp only [symActionPayoff_def, symActionPublicBenefit, symActionPrivateNet, symActionPublicCost,
    symPublicBenefit, symPrivateCost, symPrivateBenefit, symPublicCost, ↓reduceIte, Fin.reduceEq]
  norm_num

/-- Two-player normal-form payoff function `Fin 2 → (Fin 2 → Fin 3) → ℝ` associated with the
symmetric counter-terrorism bimatrix `(symMatA, symMatB)`. -/
def symBimatrixPayoff (p : Fin 2) (x : Fin 2 → Fin 3) : ℝ :=
  if p = 0 then symMatA (x 0) (x 1) else symMatB (x 0) (x 1)

/-- Definitional equality for `symBimatrixPayoff`. -/
theorem symBimatrixPayoff_def :
    symBimatrixPayoff =
      fun p x ↦ if p = 0 then symMatA (x 0) (x 1) else symMatB (x 0) (x 1) :=
  rfl

/-- Player 1 (`0`) payoff evaluation in `symBimatrixPayoff`. -/
@[simp]
theorem symBimatrixPayoff_zero (x : Fin 2 → Fin 3) :
    symBimatrixPayoff 0 x = symMatA (x 0) (x 1) :=
  rfl

/-- Player 2 (`1`) payoff evaluation in `symBimatrixPayoff`. -/
@[simp]
theorem symBimatrixPayoff_one (x : Fin 2 → Fin 3) :
    symBimatrixPayoff 1 x = symMatB (x 0) (x 1) :=
  rfl

end SymmetricGameConstruction

section PrisonersDilemma

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  match a with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

/-- Deter (`2`) strictly dominates every other action `y ≠ 2` for both players in the symmetric
counter-terrorism game. -/
theorem strictlyDominatesOn_sym_deter (p : Fin 2) {y : Fin 3} (hy : y ≠ 2) :
    GameTheory.StrictlyDominatesOn (fun _ ↦ Set.univ) symBimatrixPayoff p 2 y := by
  refine ⟨Set.mem_univ _, Set.mem_univ _, fun x _ ↦ ?_⟩
  fin_cases p <;> fin_cases y
  · rcases fin3_cases (x 1) with h1 | h1 | h1 <;> simp [symMatA_eq, h1] <;> norm_num
  · rcases fin3_cases (x 1) with h1 | h1 | h1 <;> simp [symMatA_eq, h1] <;> norm_num
  · simp at hy
  · rcases fin3_cases (x 0) with h0 | h0 | h0 <;> simp [symMatB_eq, h0] <;> norm_num
  · rcases fin3_cases (x 0) with h0 | h0 | h0 <;> simp [symMatB_eq, h0] <;> norm_num
  · simp at hy

/-- `(Deter, Deter)` (`fun _ ↦ 2`) is a pure-strategy Nash equilibrium of `symBimatrixPayoff`. -/
theorem isNashEquilibrium_sym_const_deter :
    GameTheory.IsNashEquilibrium symBimatrixPayoff (fun _ ↦ 2) := by
  rw [GameTheory.isNashEquilibrium_iff]
  intro p y
  fin_cases p <;> fin_cases y <;> simp [symMatA_eq, symMatB_eq] <;> norm_num

/-- `(Deter, Deter)` is the only pure-strategy Nash equilibrium of `symBimatrixPayoff`. -/
theorem isNashEquilibrium_sym_iff (x : Fin 2 → Fin 3) :
    GameTheory.IsNashEquilibrium symBimatrixPayoff x ↔ x = fun _ ↦ 2 := by
  refine ⟨fun hne ↦ ?_, fun hx ↦ hx ▸ isNashEquilibrium_sym_const_deter⟩
  funext p
  by_contra hp
  have hneOn : GameTheory.IsNashEquilibriumOn (fun _ ↦ Set.univ) symBimatrixPayoff x :=
    GameTheory.isNashEquilibriumOn_univ_iff.mpr hne
  exact GameTheory.ne_of_isNashEquilibriumOn_of_strictlyDominatesOn
    hneOn (strictlyDominatesOn_sym_deter p hp) rfl

/-- Existence and uniqueness of the pure Nash equilibrium `(Deter, Deter)` in the symmetric
counter-terrorism game. -/
theorem existsUnique_isNashEquilibrium_sym :
    ∃! x : Fin 2 → Fin 3, GameTheory.IsNashEquilibrium symBimatrixPayoff x :=
  ⟨fun _ ↦ 2, isNashEquilibrium_sym_const_deter, fun x hx ↦ (isNashEquilibrium_sym_iff x).mp hx⟩

/-- Prisoner's dilemma structure (`main.tex` line 64): the unique Nash equilibrium `(Deter, Deter)`
yields `(-2, -2)`, which is strictly Pareto-dominated for both players by `(Status Quo, Status Quo)`
(`(0, 0)`) and `(Preempt, Preempt)` (`(2, 2)`). -/
theorem sym_prisoners_dilemma_pareto_dominated (p : Fin 2) :
    symBimatrixPayoff p (fun _ ↦ 2) < symBimatrixPayoff p (fun _ ↦ 1) ∧
      symBimatrixPayoff p (fun _ ↦ 1) < symBimatrixPayoff p (fun _ ↦ 0) := by
  fin_cases p <;> simp [symMatA_eq, symMatB_eq]

end PrisonersDilemma

section Section1TUSolution

/-- Explicit skew-symmetric difference matrix $\bm{A} - \bm{B}$ from Section 1.1 (`main.tex`
lines 98–104). -/
theorem symMatA_sub_symMatB_eq :
    symMatA - symMatB = ![![0, -6, -12], ![6, 0, -6], ![12, 6, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symMatA_eq, symMatB_eq] <;> norm_num

/-- Pure saddle-point inequalities for $\bm{A} - \bm{B}$ at `(2, 2)` with Player 1 maximizing
rows and Player 2 minimizing columns: $(\bm{A}-\bm{B})_{i,2} \le 0 \le (\bm{A}-\bm{B})_{2,j}$. -/
theorem symMatA_sub_symMatB_saddle_ineq (i j : Fin 3) :
    (symMatA - symMatB) i 2 ≤ 0 ∧ 0 ≤ (symMatA - symMatB) 2 j := by
  rw [symMatA_sub_symMatB_eq]
  fin_cases i <;> fin_cases j <;> simp

/-- In the column-maximizing sign convention of `IsSaddlePointOn`, `(2, 2)` is a saddle point of
`-(symMatA - symMatB)` on `Set.univ ×ˢ Set.univ`. -/
theorem isSaddlePointOn_neg_symMatA_sub_symMatB :
    IsSaddlePointOn Set.univ Set.univ (-(symMatA - symMatB)) 2 2 := by
  intro i _ j _
  have hi := (symMatA_sub_symMatB_saddle_ineq i j).1
  have hj := (symMatA_sub_symMatB_saddle_ineq i j).2
  simp only [Pi.neg_apply, neg_le_neg_iff]
  exact hi.trans hj

/-- Mixed-strategy saddle-point inequalities for
`GameTheory.matrixBilinearPayoff (symMatA - symMatB)` at
`(Convexity.StdSimplex.single 2, Convexity.StdSimplex.single 2)` with value $\delta = 0$. -/
theorem matrixBilinearPayoff_sym_diff_saddle_ineq
    (p q : Convexity.StdSimplex ℝ (Fin 3)) :
    GameTheory.matrixBilinearPayoff (symMatA - symMatB) p (Convexity.StdSimplex.single 2) ≤ 0 ∧
      0 ≤ GameTheory.matrixBilinearPayoff (symMatA - symMatB)
        (Convexity.StdSimplex.single 2) q := by
  refine ⟨?_, ?_⟩
  · rw [GameTheory.matrixBilinearPayoff_single_right]
    calc ∑ i : Fin 3, p.weights i * (symMatA - symMatB) i 2
        ≤ ∑ i : Fin 3, p.weights i * 0 :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (symMatA_sub_symMatB_saddle_ineq i 2).1 (p.weights_nonneg i)
      _ = 0 := by simp
  · rw [GameTheory.matrixBilinearPayoff_single_left]
    calc (0 : ℝ) = ∑ j : Fin 3, 0 * q.weights j := by simp
      _ ≤ ∑ j : Fin 3, (symMatA - symMatB) 2 j * q.weights j :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (symMatA_sub_symMatB_saddle_ineq 2 j).2 (q.weights_nonneg j)

/-- `(Convexity.StdSimplex.single 2, Convexity.StdSimplex.single 2)` is a mixed saddle point of
`GameTheory.matrixBilinearPayoff (-(symMatA - symMatB))`. -/
theorem isSaddlePointOn_matrixBilinearPayoff_neg_sym_diff :
    IsSaddlePointOn Set.univ Set.univ
      (GameTheory.matrixBilinearPayoff (-(symMatA - symMatB)))
      (Convexity.StdSimplex.single 2) (Convexity.StdSimplex.single 2) := by
  intro p _ q _
  have hp := (matrixBilinearPayoff_sym_diff_saddle_ineq p q).1
  have hq := (matrixBilinearPayoff_sym_diff_saddle_ineq p q).2
  rw [matrixBilinearPayoff_neg_eq, matrixBilinearPayoff_neg_eq, neg_le_neg_iff]
  exact hp.trans hq

/-- Both `maximinValue` and `minimaxValue` of
`GameTheory.matrixBilinearPayoff (-(symMatA - symMatB))` equal $0$, confirming
$\delta = \mathrm{Val}(\bm{A} - \bm{B}) = 0$. -/
theorem maximinValue_and_minimaxValue_neg_sym_diff :
    GameTheory.maximinValue Set.univ Set.univ
        (GameTheory.matrixBilinearPayoff (-(symMatA - symMatB))) = 0 ∧
      GameTheory.minimaxValue Set.univ Set.univ
        (GameTheory.matrixBilinearPayoff (-(symMatA - symMatB))) = 0 := by
  have hval := GameTheory.maximinValue_eq_matrixBilinearPayoff_of_isSaddlePointOn
    isSaddlePointOn_matrixBilinearPayoff_neg_sym_diff
  have h0 : GameTheory.matrixBilinearPayoff (-(symMatA - symMatB))
      (Convexity.StdSimplex.single 2) (Convexity.StdSimplex.single 2) = 0 := by
    simp [symMatA_sub_symMatB_eq]
  exact ⟨hval.1.trans h0, hval.2.symm.trans h0⟩

/-- Disagreement payoff pair $D = (-2, -2)$ under the optimal threat strategies
$\bm{p}^* = \bm{q}^* = (0, 0, 1)^\top$ (`main.tex` line 105). -/
theorem tuDisagreement_sym_single_two :
    tuDisagreement symMatA symMatB
      (Convexity.StdSimplex.single 2) (Convexity.StdSimplex.single 2) = ![-2, -2] := by
  ext k
  fin_cases k <;> simp [symMatA_eq, symMatB_eq]

/-- Maximum joint payoff $\sigma = \max_{i,j}(a_{ij} + b_{ij}) = 4$ (`main.tex` line 105),
attained at `(0, 0)` (Preempt, Preempt). -/
theorem tuMaxSum_sym : tuMaxSum symMatA symMatB = 4 := by
  refine tuMaxSum_eq_of_le_of_exists (fun i j ↦ ?_) ⟨0, 0, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [symMatA_eq, symMatB_eq] <;> norm_num
  · simp [symMatA_eq, symMatB_eq]; norm_num

/-- Transferable-utility midpoint solution $\bm{\varphi}^* = (2, 2)$ (`main.tex` lines 107–109),
coinciding with the pure payoff pair `(symMatA 0 0, symMatB 0 0)` at `(Preempt, Preempt)` and thus
requiring no side payment. -/
theorem tuMidpointSolution_sym :
    tuMidpointSolution (tuMaxSum symMatA symMatB) 0 = ![2, 2] := by
  rw [tuMaxSum_sym]
  ext k
  fin_cases k <;> simp <;> norm_num

/-- Equality of `tuMidpointSolution (tuMaxSum symMatA symMatB) 0` with the cooperative pure-strategy
payoff vector `![symMatA 0 0, symMatB 0 0]` at `(Preempt, Preempt)`. -/
theorem tuMidpointSolution_sym_eq_pure_preempt :
    tuMidpointSolution (tuMaxSum symMatA symMatB) 0 = ![symMatA 0 0, symMatB 0 0] := by
  rw [tuMidpointSolution_sym]
  ext k
  fin_cases k <;> simp [symMatA_eq, symMatB_eq]

end Section1TUSolution

section Section1NTUNashBargaining

/-- Half-space characterization of the NTU feasible rhombus $S \subseteq \mathbb{R}^2$ from
Figure 1 (`main.tex` lines 166–189) with vertices $(-6, 6)$, $(2, 2)$, $(6, -6)$, and $(-2, -2)$. -/
theorem mem_ntuFeasibleSet_sym_iff (x : Fin 2 → ℝ) :
    x ∈ ntuFeasibleSet symMatA symMatB ↔
      x 0 + 2 * x 1 ≤ 6 ∧ 2 * x 0 + x 1 ≤ 6 ∧ -6 ≤ x 0 + 2 * x 1 ∧ -6 ≤ 2 * x 0 + x 1 := by
  let R : Set (Fin 2 → ℝ) :=
    {y | y 0 + 2 * y 1 ≤ 6 ∧ 2 * y 0 + y 1 ≤ 6 ∧ -6 ≤ y 0 + 2 * y 1 ∧ -6 ≤ 2 * y 0 + y 1}
  change x ∈ ntuFeasibleSet symMatA symMatB ↔ x ∈ R
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hRconv : Convex ℝ R := by
      intro y hy z hz a b ha hb hab
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      · nlinarith [hy.1, hz.1]
      · nlinarith [hy.2.1, hz.2.1]
      · nlinarith [hy.2.2.1, hz.2.2.1]
      · nlinarith [hy.2.2.2, hz.2.2.2]
    have hsub :
        (Set.range fun ij : Fin 3 × Fin 3 ↦ ![symMatA ij.1 ij.2, symMatB ij.1 ij.2]) ⊆ R := by
      rintro _ ⟨⟨i, j⟩, rfl⟩
      fin_cases i <;> fin_cases j <;> simp [R, symMatA_eq, symMatB_eq] <;> norm_num
    exact convexHull_min hsub hRconv hx
  · obtain ⟨h1, h2, h3, h4⟩ := hx
    set s : ℝ := (x 0 + 2 * x 1 + 6) / 12
    set t : ℝ := (2 * x 0 + x 1 + 6) / 12
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : s ≤ 1 := by dsimp [s]; linarith
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht1 : t ≤ 1 := by dsimp [t]; linarith
    let v₁ : Fin 2 → ℝ := ![-6, 6]
    let v₂ : Fin 2 → ℝ := ![2, 2]
    let v₃ : Fin 2 → ℝ := ![6, -6]
    let v₄ : Fin 2 → ℝ := ![-2, -2]
    have hv₁ : v₁ ∈ ntuFeasibleSet symMatA symMatB := by
      simpa [v₁, symMatA_eq, symMatB_eq] using purePayoff_mem_ntuFeasibleSet symMatA symMatB 0 2
    have hv₂ : v₂ ∈ ntuFeasibleSet symMatA symMatB := by
      simpa [v₂, symMatA_eq, symMatB_eq] using purePayoff_mem_ntuFeasibleSet symMatA symMatB 0 0
    have hv₃ : v₃ ∈ ntuFeasibleSet symMatA symMatB := by
      simpa [v₃, symMatA_eq, symMatB_eq] using purePayoff_mem_ntuFeasibleSet symMatA symMatB 2 0
    have hv₄ : v₄ ∈ ntuFeasibleSet symMatA symMatB := by
      simpa [v₄, symMatA_eq, symMatB_eq] using purePayoff_mem_ntuFeasibleSet symMatA symMatB 2 2
    have hconv := convex_ntuFeasibleSet symMatA symMatB
    have hleft : (1 - s) • v₄ + s • v₁ ∈ ntuFeasibleSet symMatA symMatB :=
      hconv hv₄ hv₁ (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
    have hright : (1 - s) • v₃ + s • v₂ ∈ ntuFeasibleSet symMatA symMatB :=
      hconv hv₃ hv₂ (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
    have hcomb :
        (1 - t) • ((1 - s) • v₄ + s • v₁) + t • ((1 - s) • v₃ + s • v₂) ∈
          ntuFeasibleSet symMatA symMatB :=
      hconv hleft hright (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    convert hcomb using 1
    ext k
    fin_cases k <;> simp [v₁, v₂, v₃, v₄, s, t] <;> ring

/-- Exact characterization of the Pareto optimal boundary of `ntuFeasibleSet symMatA symMatB`
(`main.tex` lines 194–195) as the union of the segment from $(-6, 6)$ to $(2, 2)$
($v = -\frac{1}{2} u + 3$) and the segment from $(2, 2)$ to $(6, -6)$ ($v = -2u + 6$). -/
theorem isParetoOptimalOn_ntuFeasibleSet_sym_iff (x : Fin 2 → ℝ) :
    GameTheory.IsParetoOptimalOn (ntuFeasibleSet symMatA symMatB) x ↔
      (-6 ≤ x 0 ∧ x 0 ≤ 2 ∧ x 1 = -(1 / 2 : ℝ) * x 0 + 3) ∨
        (2 ≤ x 0 ∧ x 0 ≤ 6 ∧ x 1 = -2 * x 0 + 6) := by
  rw [GameTheory.isParetoOptimalOn_iff]
  refine ⟨fun ⟨hxS, hmax⟩ ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := (mem_ntuFeasibleSet_sym_iff x).mp hxS
    have hface : x 0 + 2 * x 1 = 6 ∨ 2 * x 0 + x 1 = 6 := by
      by_contra hneither
      push Not at hneither
      have hlt1 : x 0 + 2 * x 1 < 6 := lt_of_le_of_ne h1 hneither.1
      have hlt2 : 2 * x 0 + x 1 < 6 := lt_of_le_of_ne h2 hneither.2
      let ε : ℝ := min ((6 - (x 0 + 2 * x 1)) / 2) (6 - (2 * x 0 + x 1))
      have hε : 0 < ε := lt_min (by linarith) (by linarith)
      let y : Fin 2 → ℝ := ![x 0, x 1 + ε]
      have hyS : y ∈ ntuFeasibleSet symMatA symMatB := by
        rw [mem_ntuFeasibleSet_sym_iff]
        have hε1 : ε ≤ (6 - (x 0 + 2 * x 1)) / 2 := min_le_left _ _
        have hε2 : ε ≤ 6 - (2 * x 0 + x 1) := min_le_right _ _
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [y] <;> linarith
      have hyx : y = x := by
        refine hmax y hyS fun k ↦ ?_
        fin_cases k
        · simp [y]
        · simp [y]; linarith
      have hy1 := congr_fun hyx 1
      simp [y] at hy1
      linarith
    rcases hface with hf1 | hf2
    · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  · rintro (⟨hx0, hx2, hx1⟩ | ⟨hx2, hx6, hx1⟩)
    · refine ⟨(mem_ntuFeasibleSet_sym_iff x).mpr
          ⟨by linarith, by linarith, by linarith, by linarith⟩,
        fun y hyS hle ↦ ?_⟩
      obtain ⟨hy1, _, _, _⟩ := (mem_ntuFeasibleSet_sym_iff y).mp hyS
      have h0 : x 0 ≤ y 0 := hle 0
      have h1 : x 1 ≤ y 1 := hle 1
      ext k
      fin_cases k <;> simp <;> linarith
    · refine ⟨(mem_ntuFeasibleSet_sym_iff x).mpr
          ⟨by linarith, by linarith, by linarith, by linarith⟩,
        fun y hyS hle ↦ ?_⟩
      obtain ⟨_, hy2, _, _⟩ := (mem_ntuFeasibleSet_sym_iff y).mp hyS
      have h0 : x 0 ≤ y 0 := hle 0
      have h1 : x 1 ≤ y 1 := hle 1
      ext k
      fin_cases k <;> simp <;> linarith

/-- Quadratic Nash product formula along the upper-left Pareto segment $v = -\frac{1}{2} u + 3$
for $u \le 2$ (`main.tex` line 195): $(u + 2)(-\frac{1}{2} u + 5) = -\frac{1}{2} u^2 + 4u + 10
\le 16$, with equality iff $u = 2$. -/
theorem nashProduct_paretoLeft_le {u : ℝ} (hu : u ≤ 2) :
    (u + 2) * ((-(1 / 2 : ℝ) * u + 3) + 2) = -(1 / 2 : ℝ) * u ^ 2 + 4 * u + 10 ∧
      -(1 / 2 : ℝ) * u ^ 2 + 4 * u + 10 ≤ 16 ∧
      (-(1 / 2 : ℝ) * u ^ 2 + 4 * u + 10 = 16 ↔ u = 2) := by
  have hid : -(1 / 2 : ℝ) * u ^ 2 + 4 * u + 10 = 18 - (1 / 2 : ℝ) * (u - 4) ^ 2 := by ring
  have hsq : (2 : ℝ) ≤ 4 - u := by linarith
  have hsq4 : (4 : ℝ) ≤ (u - 4) ^ 2 := by
    nlinarith [show (u - 4) ^ 2 = (4 - u) ^ 2 by ring]
  refine ⟨by ring, by linarith, ?_⟩
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; norm_num⟩
  nlinarith [show (u - 4) ^ 2 = (4 - u) ^ 2 by ring]

/-- Quadratic Nash product formula along the lower-right Pareto segment $v = -2u + 6$ for
$u \ge 2$ (`main.tex` line 195): $(u + 2)(-2u + 8) = -2u^2 + 4u + 16 \le 16$, with equality iff
$u = 2$. -/
theorem nashProduct_paretoRight_le {u : ℝ} (hu : 2 ≤ u) :
    (u + 2) * ((-2 * u + 6) + 2) = -2 * u ^ 2 + 4 * u + 16 ∧
      -2 * u ^ 2 + 4 * u + 16 ≤ 16 ∧
      (-2 * u ^ 2 + 4 * u + 16 = 16 ↔ u = 2) := by
  have hid : -2 * u ^ 2 + 4 * u + 16 = 18 - 2 * (u - 1) ^ 2 := by ring
  have hsq : (1 : ℝ) ≤ u - 1 := by linarith
  have hsq1 : (1 : ℝ) ≤ (u - 1) ^ 2 := by nlinarith
  refine ⟨by ring, by linarith, ?_⟩
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; norm_num⟩
  nlinarith

/-- The NTU feasible set and disagreement point `![-2, -2]` form a regular Nash bargaining problem
(`GameTheory.IsBargainingProblem`), witnessed by the strictly dominating point `![0, 0]`. -/
theorem isBargainingProblem_ntuFeasibleSet_sym :
    GameTheory.IsBargainingProblem (ntuFeasibleSet symMatA symMatB) ![-2, -2] := by
  refine isBargainingProblem_ntuFeasibleSet ⟨![0, 0], ?_, fun k ↦ ?_⟩
  · rw [mem_ntuFeasibleSet_sym_iff]
    norm_num
  · fin_cases k <;> simp

/-- `![2, 2]` is a Nash bargaining solution of `(ntuFeasibleSet symMatA symMatB, ![-2, -2])` with
optimal Nash product $(2 + 2)(2 + 2) = 16$ (`main.tex` line 195). -/
theorem isNashBargainingSol_ntuFeasibleSet_sym :
    GameTheory.IsNashBargainingSol (ntuFeasibleSet symMatA symMatB) ![-2, -2] ![2, 2] := by
  rw [GameTheory.isNashBargainingSol_iff, GameTheory.mem_individuallyRationalSet_iff]
  refine ⟨⟨(mem_ntuFeasibleSet_sym_iff ![2, 2]).mpr (by norm_num), fun k ↦ ?_⟩, fun y hy ↦ ?_⟩
  · fin_cases k <;> simp
  · rw [GameTheory.mem_individuallyRationalSet_iff, mem_ntuFeasibleSet_sym_iff] at hy
    obtain ⟨⟨hy1, hy2, _, _⟩, _⟩ := hy
    simp only [GameTheory.nashProduct_def, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_neg_eq_add]
    nlinarith [sq_nonneg ((y 0 + 2) - (y 1 + 2))]

/-- Uniqueness evaluation: `GameTheory.nashBargainingSol (ntuFeasibleSet symMatA symMatB) ![-2, -2]`
equals `![2, 2]`. -/
theorem nashBargainingSol_ntuFeasibleSet_sym :
    GameTheory.nashBargainingSol (ntuFeasibleSet symMatA symMatB) ![-2, -2] = ![2, 2] :=
  (isBargainingProblem_ntuFeasibleSet_sym.isNashBargainingSol_iff_eq.mp
    isNashBargainingSol_ntuFeasibleSet_sym).symm

end Section1NTUNashBargaining

section Section1LambdaTransfer

/-- Explicit transferred difference matrix $\lambda \bm{A} - \bm{B}$ from Section 1.3 (`main.tex`
lines 220–225). -/
theorem lambdaTransferMatrix_sym_sub_eq (lam : ℝ) :
    lambdaTransferMatrix lam symMatA - symMatB =
      ![![2 * lam - 2, -2 * lam - 4, -6 * lam - 6],
        ![4 * lam + 2, 0, -4 * lam - 2],
        ![6 * lam + 6, 2 * lam + 4, -2 * lam + 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symMatA_eq, symMatB_eq] <;> ring

/-- For every $\lambda > 0$, `(2, 2)` is a saddle point of $\lambda \bm{A} - \bm{B}$ with value
$\delta(\lambda) = -2\lambda + 2$ (`main.tex` lines 218–226). -/
theorem lambdaTransferMatrix_sym_sub_saddle_ineq {lam : ℝ} (hlam : 0 < lam) (i j : Fin 3) :
    (lambdaTransferMatrix lam symMatA - symMatB) i 2 ≤ -2 * lam + 2 ∧
      -2 * lam + 2 ≤ (lambdaTransferMatrix lam symMatA - symMatB) 2 j := by
  rw [lambdaTransferMatrix_sym_sub_eq]
  refine ⟨?_, ?_⟩
  · fin_cases i <;> simp <;> linarith
  · fin_cases j <;> simp <;> linarith

/-- In the sign convention of `IsSaddlePointOn`, `(2, 2)` is a saddle point of
`-(lambdaTransferMatrix lam symMatA - symMatB)` for all $\lambda > 0$. -/
theorem isSaddlePointOn_neg_lambdaTransferMatrix_sym_sub {lam : ℝ} (hlam : 0 < lam) :
    IsSaddlePointOn Set.univ Set.univ (-(lambdaTransferMatrix lam symMatA - symMatB)) 2 2 := by
  intro i _ j _
  have hi := (lambdaTransferMatrix_sym_sub_saddle_ineq hlam i j).1
  have hj := (lambdaTransferMatrix_sym_sub_saddle_ineq hlam i j).2
  simp only [Pi.neg_apply, neg_le_neg_iff]
  exact hi.trans hj

/-- Mixed-strategy saddle-point inequalities for
`GameTheory.matrixBilinearPayoff (lambdaTransferMatrix lam symMatA - symMatB)` at
`(Convexity.StdSimplex.single 2, Convexity.StdSimplex.single 2)` with value
$\delta(\lambda) = -2\lambda + 2$ for all $\lambda > 0$. -/
theorem matrixBilinearPayoff_lambdaTransfer_sym_diff_saddle_ineq {lam : ℝ} (hlam : 0 < lam)
    (p q : Convexity.StdSimplex ℝ (Fin 3)) :
    GameTheory.matrixBilinearPayoff (lambdaTransferMatrix lam symMatA - symMatB)
        p (Convexity.StdSimplex.single 2) ≤ -2 * lam + 2 ∧
      -2 * lam + 2 ≤
        GameTheory.matrixBilinearPayoff (lambdaTransferMatrix lam symMatA - symMatB)
          (Convexity.StdSimplex.single 2) q := by
  refine ⟨?_, ?_⟩
  · rw [GameTheory.matrixBilinearPayoff_single_right]
    calc ∑ i : Fin 3, p.weights i * (lambdaTransferMatrix lam symMatA - symMatB) i 2
        ≤ ∑ i : Fin 3, p.weights i * (-2 * lam + 2) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left
              (lambdaTransferMatrix_sym_sub_saddle_ineq hlam i 2).1 (p.weights_nonneg i)
      _ = (∑ i : Fin 3, p.weights i) * (-2 * lam + 2) := (Finset.sum_mul _ _ _).symm
      _ = -2 * lam + 2 := by rw [p.total_of_fintype, one_mul]
  · rw [GameTheory.matrixBilinearPayoff_single_left]
    calc -2 * lam + 2 = (-2 * lam + 2) * ∑ j : Fin 3, q.weights j := by
          rw [q.total_of_fintype, mul_one]
      _ = ∑ j : Fin 3, (-2 * lam + 2) * q.weights j := Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin 3, (lambdaTransferMatrix lam symMatA - symMatB) 2 j * q.weights j :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right
              (lambdaTransferMatrix_sym_sub_saddle_ineq hlam 2 j).2 (q.weights_nonneg j)

/-- For all $\lambda > 0$, `(Convexity.StdSimplex.single 2, Convexity.StdSimplex.single 2)` is a
mixed saddle point of
`GameTheory.matrixBilinearPayoff (-(lambdaTransferMatrix lam symMatA - symMatB))`. -/
theorem isSaddlePointOn_matrixBilinearPayoff_neg_lambdaTransfer_sym_diff {lam : ℝ}
    (hlam : 0 < lam) :
    IsSaddlePointOn Set.univ Set.univ
      (GameTheory.matrixBilinearPayoff (-(lambdaTransferMatrix lam symMatA - symMatB)))
      (Convexity.StdSimplex.single 2) (Convexity.StdSimplex.single 2) := by
  intro p _ q _
  have hp := (matrixBilinearPayoff_lambdaTransfer_sym_diff_saddle_ineq hlam p q).1
  have hq := (matrixBilinearPayoff_lambdaTransfer_sym_diff_saddle_ineq hlam p q).2
  rw [matrixBilinearPayoff_neg_eq, matrixBilinearPayoff_neg_eq, neg_le_neg_iff]
  exact hp.trans hq

/-- Both `maximinValue` and `minimaxValue` of
`GameTheory.matrixBilinearPayoff (-(lambdaTransferMatrix lam symMatA - symMatB))` equal
$-(-2\lambda + 2)$, confirming $\delta(\lambda) = -2\lambda + 2$. -/
theorem maximinValue_and_minimaxValue_neg_lambdaTransfer_sym_diff {lam : ℝ} (hlam : 0 < lam) :
    GameTheory.maximinValue Set.univ Set.univ
        (GameTheory.matrixBilinearPayoff (-(lambdaTransferMatrix lam symMatA - symMatB))) =
      -(-2 * lam + 2) ∧
      GameTheory.minimaxValue Set.univ Set.univ
        (GameTheory.matrixBilinearPayoff (-(lambdaTransferMatrix lam symMatA - symMatB))) =
      -(-2 * lam + 2) := by
  have hval := GameTheory.maximinValue_eq_matrixBilinearPayoff_of_isSaddlePointOn
    (isSaddlePointOn_matrixBilinearPayoff_neg_lambdaTransfer_sym_diff hlam)
  have h0 : GameTheory.matrixBilinearPayoff (-(lambdaTransferMatrix lam symMatA - symMatB))
      (Convexity.StdSimplex.single 2) (Convexity.StdSimplex.single 2) = -(-2 * lam + 2) := by
    simp [lambdaTransferMatrix_sym_sub_eq]
  exact ⟨hval.1.trans h0, hval.2.symm.trans h0⟩

/-- Case 1 ($0 < \lambda \le \frac{1}{2}$, `main.tex` line 231): $\sigma(\lambda) = -6\lambda + 6$,
attained at `(0, 2)`. -/
theorem tuMaxSum_lambdaTransfer_sym_case1 {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) :
    tuMaxSum (lambdaTransferMatrix lam symMatA) symMatB = -6 * lam + 6 := by
  refine tuMaxSum_eq_of_le_of_exists (fun i j ↦ ?_) ⟨0, 2, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [symMatA_eq, symMatB_eq] <;> linarith
  · simp [symMatA_eq, symMatB_eq]; ring

/-- Case 2 ($\frac{1}{2} \le \lambda \le 2$, `main.tex` line 232): $\sigma(\lambda) = 2\lambda + 2$,
attained at `(0, 0)`. -/
theorem tuMaxSum_lambdaTransfer_sym_case2 {lam : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 2) :
    tuMaxSum (lambdaTransferMatrix lam symMatA) symMatB = 2 * lam + 2 := by
  refine tuMaxSum_eq_of_le_of_exists (fun i j ↦ ?_) ⟨0, 0, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [symMatA_eq, symMatB_eq] <;> linarith
  · simp [symMatA_eq, symMatB_eq]; ring

/-- Case 3 ($\lambda \ge 2$, `main.tex` line 233): $\sigma(\lambda) = 6\lambda - 6$,
attained at `(2, 0)`. -/
theorem tuMaxSum_lambdaTransfer_sym_case3 {lam : ℝ} (hlam2 : 2 ≤ lam) :
    tuMaxSum (lambdaTransferMatrix lam symMatA) symMatB = 6 * lam - 6 := by
  refine tuMaxSum_eq_of_le_of_exists (fun i j ↦ ?_) ⟨2, 0, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [symMatA_eq, symMatB_eq] <;> linarith
  · simp [symMatA_eq, symMatB_eq]; ring

/-- Case 1 ($0 < \lambda \le \frac{1}{2}$, `main.tex` lines 238–246): closed-form candidate
$\bm{\varphi}(\lambda) = (-4 + 4/\lambda, -2\lambda + 2)$, which lies outside `ntuFeasibleSet`. -/
theorem lambdaTransferSolution_sym_case1 {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2) :
    lambdaTransferSolution lam
        (tuMaxSum (lambdaTransferMatrix lam symMatA) symMatB) (-2 * lam + 2) =
      ![-4 + 4 / lam, -2 * lam + 2] ∧
      lambdaTransferSolution lam
        (tuMaxSum (lambdaTransferMatrix lam symMatA) symMatB) (-2 * lam + 2) ∉
          ntuFeasibleSet symMatA symMatB := by
  have heq :
      lambdaTransferSolution lam
          (tuMaxSum (lambdaTransferMatrix lam symMatA) symMatB) (-2 * lam + 2) =
        ![-4 + 4 / lam, -2 * lam + 2] := by
    rw [tuMaxSum_lambdaTransfer_sym_case1 hlam0 hlam1]
    ext k
    fin_cases k
    · change ((-6 * lam + 6) + (-2 * lam + 2)) / (2 * lam) = -4 + 4 / lam
      field_simp [hlam0.ne']
      ring
    · change ((-6 * lam + 6) - (-2 * lam + 2)) / 2 = -2 * lam + 2
      ring
  refine ⟨heq, fun hmem ↦ ?_⟩
  rw [heq, mem_ntuFeasibleSet_sym_iff] at hmem
  have h8 : (8 : ℝ) ≤ 4 / lam := by
    rw [le_div_iff₀ hlam0]
    linarith
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmem
  linarith [hmem.2.1]

/-- Case 2 ($\frac{1}{2} \le \lambda \le 2$, `main.tex` lines 247–249): closed-form candidate
$\bm{\varphi}(\lambda) = (2/\lambda, 2\lambda)$, which enters `ntuFeasibleSet` iff $\lambda = 1$. -/
theorem lambdaTransferSolution_sym_case2 {lam : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 2) :
    lambdaTransferSolution lam
        (tuMaxSum (lambdaTransferMatrix lam symMatA) symMatB) (-2 * lam + 2) =
      ![2 / lam, 2 * lam] ∧
      (lambdaTransferSolution lam
          (tuMaxSum (lambdaTransferMatrix lam symMatA) symMatB) (-2 * lam + 2) ∈
            ntuFeasibleSet symMatA symMatB ↔ lam = 1) := by
  have hlam0 : 0 < lam := by linarith
  have heq :
      lambdaTransferSolution lam
          (tuMaxSum (lambdaTransferMatrix lam symMatA) symMatB) (-2 * lam + 2) =
        ![2 / lam, 2 * lam] := by
    rw [tuMaxSum_lambdaTransfer_sym_case2 hlam1 hlam2]
    ext k
    fin_cases k
    · change ((2 * lam + 2) + (-2 * lam + 2)) / (2 * lam) = 2 / lam
      field_simp [hlam0.ne']
      ring
    · change ((2 * lam + 2) - (-2 * lam + 2)) / 2 = 2 * lam
      ring
  refine ⟨heq, fun hmem ↦ ?_, fun h1 ↦ ?_⟩
  · rw [heq, mem_ntuFeasibleSet_sym_iff] at hmem
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmem
    obtain ⟨ha, hb, _, _⟩ := hmem
    have ha0 : 2 / lam ≤ 6 - 4 * lam := by linarith
    have hb0 : 2 / lam ≤ 3 - lam := by linarith
    have ha' : 2 + 4 * lam ^ 2 ≤ 6 * lam := by
      have := (div_le_iff₀ hlam0).mp ha0
      nlinarith
    have hb' : 2 + lam ^ 2 ≤ 3 * lam := by
      have := (div_le_iff₀ hlam0).mp hb0
      nlinarith
    have hle1 : lam ≤ 1 := by
      nlinarith [show 2 * (2 * lam - 1) * (lam - 1) = (2 + 4 * lam ^ 2) - 6 * lam by ring]
    have hge1 : 1 ≤ lam := by
      nlinarith [show (lam - 1) * (lam - 2) = (2 + lam ^ 2) - 3 * lam by ring]
    linarith
  · rw [heq, h1, mem_ntuFeasibleSet_sym_iff]
    norm_num

/-- Case 3 ($\lambda \ge 2$, `main.tex` lines 251–254): closed-form candidate
$\bm{\varphi}(\lambda) = (2 - 2/\lambda, 4\lambda - 4)$, which lies outside `ntuFeasibleSet`. -/
theorem lambdaTransferSolution_sym_case3 {lam : ℝ} (hlam2 : 2 ≤ lam) :
    lambdaTransferSolution lam
        (tuMaxSum (lambdaTransferMatrix lam symMatA) symMatB) (-2 * lam + 2) =
      ![2 - 2 / lam, 4 * lam - 4] ∧
      lambdaTransferSolution lam
        (tuMaxSum (lambdaTransferMatrix lam symMatA) symMatB) (-2 * lam + 2) ∉
          ntuFeasibleSet symMatA symMatB := by
  have hlam0 : 0 < lam := by linarith
  have heq :
      lambdaTransferSolution lam
          (tuMaxSum (lambdaTransferMatrix lam symMatA) symMatB) (-2 * lam + 2) =
        ![2 - 2 / lam, 4 * lam - 4] := by
    rw [tuMaxSum_lambdaTransfer_sym_case3 hlam2]
    ext k
    fin_cases k
    · change ((6 * lam - 6) + (-2 * lam + 2)) / (2 * lam) = 2 - 2 / lam
      field_simp [hlam0.ne']
      ring
    · change ((6 * lam - 6) - (-2 * lam + 2)) / 2 = 4 * lam - 4
      ring
  refine ⟨heq, fun hmem ↦ ?_⟩
  rw [heq, mem_ntuFeasibleSet_sym_iff] at hmem
  have hle1 : 2 / lam ≤ 1 := by
    rw [div_le_iff₀ hlam0]
    linarith
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmem
  linarith [hmem.1]

/-- Across all $\lambda > 0$, the $\lambda$-transfer candidate $\bm{\varphi}(\lambda)$ lies in the
NTU feasible set $S$ if and only if $\lambda = \lambda^* = 1$ (`main.tex` line 256). -/
theorem lambdaTransferSolution_sym_mem_ntuFeasibleSet_iff {lam : ℝ} (hlam : 0 < lam) :
    lambdaTransferSolution lam
        (tuMaxSum (lambdaTransferMatrix lam symMatA) symMatB) (-2 * lam + 2) ∈
      ntuFeasibleSet symMatA symMatB ↔ lam = 1 := by
  rcases le_or_gt lam (1 / 2) with h1 | h1
  · refine ⟨fun hmem ↦ False.elim ((lambdaTransferSolution_sym_case1 hlam h1).2 hmem), ?_⟩
    intro h
    linarith
  · rcases le_or_gt lam 2 with h2 | h2
    · exact (lambdaTransferSolution_sym_case2 (le_of_lt h1) h2).2
    · refine ⟨fun hmem ↦ False.elim ((lambdaTransferSolution_sym_case3 (le_of_lt h2)).2 hmem), ?_⟩
      intro h
      linarith

/-- At $\lambda^* = 1$, the $\lambda$-transfer solution evaluates to $(2, 2)$ (`main.tex` line 256).
-/
theorem lambdaTransferSolution_sym_one :
    lambdaTransferSolution 1
        (tuMaxSum (lambdaTransferMatrix 1 symMatA) symMatB) (-2 * (1 : ℝ) + 2) = ![2, 2] := by
  rw [(lambdaTransferSolution_sym_case2 (by norm_num) (by norm_num)).1]
  ext k
  fin_cases k <;> simp

/-- Unified conclusion of Section 1 (`main.tex` line 258): the TU midpoint solution, the NTU Nash
bargaining solution, and the NTU $\lambda$-transfer solution at $\lambda^* = 1$ all yield $(2, 2)$,
corresponding to the cooperative joint-preemption profile `(Preempt, Preempt)`, whereas the unique
non-cooperative Nash equilibrium `(Deter, Deter)` yields $(-2, -2)$. -/
theorem symmetric_cooperative_solutions_coincide :
    tuMidpointSolution (tuMaxSum symMatA symMatB) 0 = ![2, 2] ∧
      GameTheory.nashBargainingSol (ntuFeasibleSet symMatA symMatB) ![-2, -2] = ![2, 2] ∧
      lambdaTransferSolution 1
        (tuMaxSum (lambdaTransferMatrix 1 symMatA) symMatB) (-2 * (1 : ℝ) + 2) = ![2, 2] ∧
      ![symMatA 0 0, symMatB 0 0] = (![2, 2] : Fin 2 → ℝ) ∧
      ![symMatA 2 2, symMatB 2 2] = (![-2, -2] : Fin 2 → ℝ) := by
  refine ⟨tuMidpointSolution_sym, nashBargainingSol_ntuFeasibleSet_sym,
    lambdaTransferSolution_sym_one, ?_, ?_⟩
  · ext k; fin_cases k <;> simp [symMatA_eq, symMatB_eq]
  · ext k; fin_cases k <;> simp [symMatA_eq, symMatB_eq]

end Section1LambdaTransfer

end Papers.arxiv_2101_01079

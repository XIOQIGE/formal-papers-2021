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
import Mathlib.Tactic.Ring

/-!
# Generalized Counter-Terrorism Bimatrix Game and Cooperative Solutions

This module formalizes Section 2 of Sung Chan Choi, *"Counter-terrorism analysis using
cooperative game theory"* (`arXiv:2101.01079`, lines 267–516), extending the symmetric
counter-terrorism model of Arce M. and Sandler (2005) to general four-parameter and reduced
two-parameter payoff bimatrices and solving the resulting cooperative game via the transferable
utility (TU), Nash bargaining (NTU), and $\lambda$-transfer (NTU) frameworks:

- **Four-parameter general bimatrix (`genMatA4`, `genMatB4`, `genBimatrixPayoff4`)**:
  parameterized by preemption public benefit $B$ and private cost $c$ and deterrence private
  benefit $b$ and public cost $C$ under $B < c < 2B$ and $C < b < 2C$. Specializing to
  $(4, 6, 6, 4)$ recovers the Section 1 bimatrix, `Deter` (`2`) strictly dominates `Preempt` (`0`)
  and `Status Quo` (`1`) for both players, `(Deter, Deter)` is the unique pure Nash equilibrium
  with payoff $(b - 2C, b - 2C)$, and `(Preempt, Preempt)` yields $(2B - c, 2B - c)$, strictly
  Pareto-dominating $(b - 2C, b - 2C)$.
- **Two-parameter reduction (`genMatU`, `genMatV`, `genBimatrixPayoff2`)**: setting $B = C$,
  $c = \alpha B$, and $b = \beta C$ with $1 < \alpha, \beta < 2$ and factoring out $B$ yields
  $(\bm{U}, \bm{V})$ with unique pure Nash equilibrium `(Deter, Deter)` and payoff
  $(-(2 - \beta), -(2 - \beta))$.
- **Section 2.1 TU solution**: `(2, 2)` is a saddle point of $\bm{U} - \bm{V}$ with value
  $\delta = 0$, giving threat strategies $(0, 0, 1)^\top$, disagreement point
  $(-(2 - \beta), -(2 - \beta))$, maximal joint sum $\sigma = 2(2 - \alpha)$ at `(0, 0)`, and TU
  solution $\bm{\varphi}^* = (2 - \alpha, 2 - \alpha)$ (requiring no side payment and scaling back
  by $B$ to $(2B - c, 2B - c)$).
- **Section 2.2 NTU Nash bargaining solution**: supporting half-space bounds and Pareto boundary
  segments for both Case 1 ($\alpha \le \beta$, segments $P_1, P_2$) and Case 2 ($\alpha \ge \beta$,
  segments $Q_1^*, Q_1, Q_2, Q_2^*$), unified payoff sum bound $u + v \le 2(2 - \alpha)$, exact 1D
  quadratic segment maximizations, and unified Nash bargaining solution
  $(\bar{u}, \bar{v}) = (2 - \alpha, 2 - \alpha)$ with maximum Nash product
  $(4 - \alpha - \beta)^2$ for all $1 < \alpha, \beta < 2$.
- **Section 2.3 NTU $\lambda$-transfer solution**: saddle point of $\lambda\bm{U} - \bm{V}$ at
  `(2, 2)` with $\delta(\lambda) = (1 - \lambda)(2 - \beta)$, parameter inequality
  $\beta / (3 - \alpha) < \alpha$, exact characterization of
  $\sigma(\lambda) = (\lambda + 1)(2 - \alpha)$ on
  $(\alpha + \max(\alpha, \beta))/2 - 1 \le \lambda \le
  \min(1/(\alpha - 1), 2/(\alpha + \beta - 2))$, closed-form candidate $\bm{\varphi}(\lambda)$, and
  global uniqueness $\bm{\varphi}(\lambda) \in S \iff \lambda = 1$ for all $\lambda > 0$.

## Main declarations

- `Papers.arxiv_2101_01079.genMatA4`, `Papers.arxiv_2101_01079.genMatB4`,
  `Papers.arxiv_2101_01079.genBimatrixPayoff4`
- `Papers.arxiv_2101_01079.genMatA4_spec_four_six`,
  `Papers.arxiv_2101_01079.genMatB4_spec_four_six`
- `Papers.arxiv_2101_01079.strictlyDominates_deter_genBimatrixPayoff4`,
  `Papers.arxiv_2101_01079.isNashEquilibrium_genBimatrixPayoff4_iff`,
  `Papers.arxiv_2101_01079.existsUnique_isNashEquilibrium_genBimatrixPayoff4`,
  `Papers.arxiv_2101_01079.preempt_stronglyDominates_deter_genBimatrixPayoff4`
- `Papers.arxiv_2101_01079.genMatU`, `Papers.arxiv_2101_01079.genMatV`,
  `Papers.arxiv_2101_01079.genBimatrixPayoff2`
- `Papers.arxiv_2101_01079.genMatA4_eq_mul_genMatU`,
  `Papers.arxiv_2101_01079.genMatB4_eq_mul_genMatV`,
  `Papers.arxiv_2101_01079.isNashEquilibrium_genBimatrixPayoff2_iff`
- `Papers.arxiv_2101_01079.isSaddlePointOn_genMatSub_two_two`,
  `Papers.arxiv_2101_01079.isSaddlePointOn_matrixBilinearPayoff_genMatSub`,
  `Papers.arxiv_2101_01079.tuMaxSum_genMat`,
  `Papers.arxiv_2101_01079.tuMidpointSolution_genMat`
- `Papers.arxiv_2101_01079.ntuFeasibleSet_genMat_le_P1`,
  `Papers.arxiv_2101_01079.ntuFeasibleSet_genMat_le_P2`,
  `Papers.arxiv_2101_01079.ntuFeasibleSet_genMat_le_Q1`,
  `Papers.arxiv_2101_01079.ntuFeasibleSet_genMat_le_Q2`,
  `Papers.arxiv_2101_01079.ntuFeasibleSet_genMat_le_Q1Star`,
  `Papers.arxiv_2101_01079.ntuFeasibleSet_genMat_le_Q2Star`,
  `Papers.arxiv_2101_01079.ntuFeasibleSet_genMat_sum_le`
- `Papers.arxiv_2101_01079.isNashBargainingSol_genMat`,
  `Papers.arxiv_2101_01079.nashBargainingSol_genMat`,
  `Papers.arxiv_2101_01079.nashProduct_genMat_sol`
- `Papers.arxiv_2101_01079.isSaddlePointOn_lambdaTransfer_genMat`,
  `Papers.arxiv_2101_01079.div_three_sub_lt_self`,
  `Papers.arxiv_2101_01079.tuMaxSum_lambdaTransfer_genMat_iff`,
  `Papers.arxiv_2101_01079.lambdaTransferSolution_genMat_eq`,
  `Papers.arxiv_2101_01079.lambdaTransferSolution_genMat_mem_ntuFeasibleSet_iff`

## Source correspondence

- `main.tex` lines 267–280 (`\section{Generalization}`, `\eqref{bimatrix-general}`): `genMatA4`,
  `genMatB4`, `genBimatrixPayoff4`, `genMatA4_spec_four_six`, `genMatB4_spec_four_six`,
  `strictlyDominates_deter_genBimatrixPayoff4`, `isNashEquilibrium_genBimatrixPayoff4_iff`,
  `existsUnique_isNashEquilibrium_genBimatrixPayoff4`, `genBimatrixPayoff4_deter_deter`,
  `genBimatrixPayoff4_preempt_preempt`, `preempt_stronglyDominates_deter_genBimatrixPayoff4`.
- `main.tex` lines 282–292 (two-parameter reduction $(\bm{U}, \bm{V})$): `genMatU`, `genMatV`,
  `genBimatrixPayoff2`, `genMatA4_eq_mul_genMatU`, `genMatB4_eq_mul_genMatV`,
  `isNashEquilibrium_genBimatrixPayoff2_iff`, `existsUnique_isNashEquilibrium_genBimatrixPayoff2`,
  `genBimatrixPayoff2_deter_deter`.
- `main.tex` lines 296–326 (`\subsection{TU solution}`): `isSaddlePointOn_genMatSub_two_two`,
  `isSaddlePointOn_matrixBilinearPayoff_genMatSub`, `tuDisagreement_genMat_single_two`,
  `tuMaxSum_genMat`, `tuMidpointSolution_genMat`, `smul_tuMidpointSolution_genMat`.
- `main.tex` lines 330–476 (`\subsection{NTU solution based on the Nash Bargaining Model}`,
  `Figure \ref{NTU set1}`, `Figure \ref{NTU set2}`, `\eqref{P1}`, `\eqref{P2}`, `\eqref{Q1*}`,
  `\eqref{Q2*}`, `\eqref{Q1}`): `ntuFeasibleSet_genMat_le_P1`, `ntuFeasibleSet_genMat_le_P2`,
  `segment_P1_mem_ntuFeasibleSet`, `segment_P2_mem_ntuFeasibleSet`,
  `ntuFeasibleSet_genMat_le_Q1`, `ntuFeasibleSet_genMat_le_Q2`,
  `ntuFeasibleSet_genMat_le_Q1Star`, `ntuFeasibleSet_genMat_le_Q2Star`,
  `segment_Q1Star_mem_ntuFeasibleSet`, `segment_Q1_mem_ntuFeasibleSet`,
  `segment_Q2_mem_ntuFeasibleSet`, `segment_Q2Star_mem_ntuFeasibleSet`,
  `ntuFeasibleSet_genMat_sum_le`, `max_nashProduct_segment_P1`, `max_nashProduct_segment_P2`,
  `max_nashProduct_segment_Q1Star`, `max_nashProduct_segment_Q2Star`, `max_nashProduct_segment_Q1`,
  `max_nashProduct_segment_Q2`, `isNashBargainingSol_genMat`, `nashBargainingSol_genMat`,
  `nashProduct_genMat_sol`.
- `main.tex` lines 479–516 (`\subsection{NTU solution based on the lambda transfer approach}`):
  `isSaddlePointOn_lambdaTransfer_genMat`, `matrixBilinearPayoff_lambdaTransfer_genMat_single_two`,
  `div_three_sub_lt_self`, `tuMaxSum_lambdaTransfer_genMat_iff`,
  `lambdaTransferSolution_genMat_eq`, `lambdaTransferSolution_genMat_one`,
  `lambdaTransferSolution_genMat_mem_ntuFeasibleSet_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_01079

section FourParameterGame

/-- Player 1's $3 \times 3$ payoff matrix in the generalized counter-terrorism bimatrix game
`\eqref{bimatrix-general}` of Arce M. and Sandler (2005), where action `0` is `Preempt`, `1` is
`Status Quo`, and `2` is `Deter`. -/
def genMatA4 (B c b C : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![2 * B - c, B - c, B - c - C],
    ![B, 0, -C],
    ![B + b - C, b - C, b - 2 * C]]

/-- Definitional equality for `genMatA4`. -/
theorem genMatA4_def (B c b C : ℝ) :
    genMatA4 B c b C =
      ![![2 * B - c, B - c, B - c - C],
        ![B, 0, -C],
        ![B + b - C, b - C, b - 2 * C]] :=
  rfl

@[simp] theorem genMatA4_zero_zero (B c b C : ℝ) : genMatA4 B c b C 0 0 = 2 * B - c := rfl
@[simp] theorem genMatA4_zero_one (B c b C : ℝ) : genMatA4 B c b C 0 1 = B - c := rfl
@[simp] theorem genMatA4_zero_two (B c b C : ℝ) : genMatA4 B c b C 0 2 = B - c - C := rfl
@[simp] theorem genMatA4_one_zero (B c b C : ℝ) : genMatA4 B c b C 1 0 = B := rfl
@[simp] theorem genMatA4_one_one (B c b C : ℝ) : genMatA4 B c b C 1 1 = 0 := rfl
@[simp] theorem genMatA4_one_two (B c b C : ℝ) : genMatA4 B c b C 1 2 = -C := rfl
@[simp] theorem genMatA4_two_zero (B c b C : ℝ) : genMatA4 B c b C 2 0 = B + b - C := rfl
@[simp] theorem genMatA4_two_one (B c b C : ℝ) : genMatA4 B c b C 2 1 = b - C := rfl
@[simp] theorem genMatA4_two_two (B c b C : ℝ) : genMatA4 B c b C 2 2 = b - 2 * C := rfl

/-- Player 2's $3 \times 3$ payoff matrix in the generalized counter-terrorism bimatrix game
`\eqref{bimatrix-general}` of Arce M. and Sandler (2005). -/
def genMatB4 (B c b C : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![2 * B - c, B, B + b - C],
    ![B - c, 0, b - C],
    ![B - c - C, -C, b - 2 * C]]

/-- Definitional equality for `genMatB4`. -/
theorem genMatB4_def (B c b C : ℝ) :
    genMatB4 B c b C =
      ![![2 * B - c, B, B + b - C],
        ![B - c, 0, b - C],
        ![B - c - C, -C, b - 2 * C]] :=
  rfl

@[simp] theorem genMatB4_zero_zero (B c b C : ℝ) : genMatB4 B c b C 0 0 = 2 * B - c := rfl
@[simp] theorem genMatB4_zero_one (B c b C : ℝ) : genMatB4 B c b C 0 1 = B := rfl
@[simp] theorem genMatB4_zero_two (B c b C : ℝ) : genMatB4 B c b C 0 2 = B + b - C := rfl
@[simp] theorem genMatB4_one_zero (B c b C : ℝ) : genMatB4 B c b C 1 0 = B - c := rfl
@[simp] theorem genMatB4_one_one (B c b C : ℝ) : genMatB4 B c b C 1 1 = 0 := rfl
@[simp] theorem genMatB4_one_two (B c b C : ℝ) : genMatB4 B c b C 1 2 = b - C := rfl
@[simp] theorem genMatB4_two_zero (B c b C : ℝ) : genMatB4 B c b C 2 0 = B - c - C := rfl
@[simp] theorem genMatB4_two_one (B c b C : ℝ) : genMatB4 B c b C 2 1 = -C := rfl
@[simp] theorem genMatB4_two_two (B c b C : ℝ) : genMatB4 B c b C 2 2 = b - 2 * C := rfl

/-- Symmetry relation between Player 2's and Player 1's four-parameter payoff matrices. -/
theorem genMatB4_eq_transpose (B c b C : ℝ) (i j : Fin 3) :
    genMatB4 B c b C i j = genMatA4 B c b C j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Strategic-form utility profile for the four-parameter generalized counter-terrorism game
`\eqref{bimatrix-general}`. -/
def genBimatrixPayoff4 (B c b C : ℝ) : Fin 2 → (Fin 2 → Fin 3) → ℝ :=
  fun p x ↦ if p = 0 then genMatA4 B c b C (x 0) (x 1) else genMatB4 B c b C (x 0) (x 1)

/-- Definitional equality for `genBimatrixPayoff4`. -/
theorem genBimatrixPayoff4_def (B c b C : ℝ) :
    genBimatrixPayoff4 B c b C =
      fun p x ↦ if p = 0 then genMatA4 B c b C (x 0) (x 1) else genMatB4 B c b C (x 0) (x 1) :=
  rfl

/-- Player 1's utility in `genBimatrixPayoff4`. -/
@[simp]
theorem genBimatrixPayoff4_zero (B c b C : ℝ) (x : Fin 2 → Fin 3) :
    genBimatrixPayoff4 B c b C 0 x = genMatA4 B c b C (x 0) (x 1) :=
  rfl

/-- Player 2's utility in `genBimatrixPayoff4`. -/
@[simp]
theorem genBimatrixPayoff4_one (B c b C : ℝ) (x : Fin 2 → Fin 3) :
    genBimatrixPayoff4 B c b C 1 x = genMatB4 B c b C (x 0) (x 1) :=
  rfl

/-- Specializing `genMatA4` to $(B, c, b, C) = (4, 6, 6, 4)$ recovers Player 1's Section 1 payoff
matrix `\eqref{bimatrix}`. -/
theorem genMatA4_spec_four_six :
    genMatA4 4 6 6 4 = ![![2, -2, -6], ![4, 0, -4], ![6, 2, -2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- Specializing `genMatB4` to $(B, c, b, C) = (4, 6, 6, 4)$ recovers Player 2's Section 1 payoff
matrix `\eqref{bimatrix}`. -/
theorem genMatB4_spec_four_six :
    genMatB4 4 6 6 4 = ![![2, 4, 6], ![-2, 0, 2], ![-6, -4, -2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem genMatA4_lt_two_of_ne {B c b C : ℝ} (hBc : B < c) (hCb : C < b)
    {a : Fin 3} (ha : a ≠ 2) (j : Fin 3) :
    genMatA4 B c b C a j < genMatA4 B c b C 2 j := by
  fin_cases a
  · fin_cases j <;> simp <;> linarith
  · fin_cases j <;> simp <;> linarith
  · exact absurd rfl ha

/-- Under $B < c$ and $C < b$, `Deter` (`2`) strictly dominates both `Preempt` (`0`) and
`Status Quo` (`1`) for both players in the four-parameter game `\eqref{bimatrix-general}`. -/
theorem strictlyDominates_deter_genBimatrixPayoff4 {B c b C : ℝ} (hBc : B < c) (hCb : C < b)
    (p : Fin 2) {a : Fin 3} (ha : a ≠ 2) :
    GameTheory.StrictlyDominatesOn (fun _ ↦ Set.univ) (genBimatrixPayoff4 B c b C) p 2 a := by
  refine ⟨Set.mem_univ 2, Set.mem_univ a, fun x _ ↦ ?_⟩
  fin_cases p
  · simpa using genMatA4_lt_two_of_ne hBc hCb ha (x 1)
  · simpa [genMatB4_eq_transpose] using genMatA4_lt_two_of_ne hBc hCb ha (x 0)

/-- Under $B < c$ and $C < b$, `(Deter, Deter)` (`fun _ ↦ 2`) is the unique pure Nash equilibrium
of `genBimatrixPayoff4 B c b C`. -/
theorem isNashEquilibrium_genBimatrixPayoff4_iff {B c b C : ℝ} (hBc : B < c) (hCb : C < b)
    (x : Fin 2 → Fin 3) :
    GameTheory.IsNashEquilibrium (genBimatrixPayoff4 B c b C) x ↔ x = fun _ ↦ 2 := by
  constructor
  · intro hne
    have hneOn : GameTheory.IsNashEquilibriumOn (fun _ ↦ Set.univ)
        (genBimatrixPayoff4 B c b C) x :=
      GameTheory.isNashEquilibriumOn_univ_iff.mpr hne
    ext p
    by_contra hp
    have hp' : x p ≠ 2 := fun h ↦ hp (congrArg Fin.val h)
    exact GameTheory.ne_of_isNashEquilibriumOn_of_strictlyDominatesOn hneOn
      (strictlyDominates_deter_genBimatrixPayoff4 hBc hCb p hp') rfl
  · rintro rfl
    rw [GameTheory.isNashEquilibrium_iff]
    intro p y
    by_cases hy : y = 2
    · subst hy
      simp
    · fin_cases p
      · simpa using (genMatA4_lt_two_of_ne hBc hCb hy 2).le
      · simpa [genMatB4_eq_transpose] using (genMatA4_lt_two_of_ne hBc hCb hy 2).le

/-- Existence and uniqueness of the pure Nash equilibrium `(Deter, Deter)` in the four-parameter
generalized counter-terrorism game. -/
theorem existsUnique_isNashEquilibrium_genBimatrixPayoff4 {B c b C : ℝ}
    (hBc : B < c) (hCb : C < b) :
    ∃! x : Fin 2 → Fin 3, GameTheory.IsNashEquilibrium (genBimatrixPayoff4 B c b C) x :=
  ⟨fun _ ↦ 2, (isNashEquilibrium_genBimatrixPayoff4_iff hBc hCb _).mpr rfl,
    fun _ hx ↦ (isNashEquilibrium_genBimatrixPayoff4_iff hBc hCb _).mp hx⟩

/-- Payoff pair at the non-cooperative equilibrium `(Deter, Deter)` in `\eqref{bimatrix-general}`.
-/
theorem genBimatrixPayoff4_deter_deter (B c b C : ℝ) :
    genBimatrixPayoff4 B c b C 0 (fun _ ↦ 2) = b - 2 * C ∧
      genBimatrixPayoff4 B c b C 1 (fun _ ↦ 2) = b - 2 * C :=
  ⟨rfl, rfl⟩

/-- Payoff pair at the mutual preemption profile `(Preempt, Preempt)` in `\eqref{bimatrix-general}`.
-/
theorem genBimatrixPayoff4_preempt_preempt (B c b C : ℝ) :
    genBimatrixPayoff4 B c b C 0 (fun _ ↦ 0) = 2 * B - c ∧
      genBimatrixPayoff4 B c b C 1 (fun _ ↦ 0) = 2 * B - c :=
  ⟨rfl, rfl⟩

/-- Under $c < 2B$ and $b < 2C$, the mutual preemption outcome `(Preempt, Preempt)` strictly
Pareto-dominates the non-cooperative Nash equilibrium `(Deter, Deter)` in
`\eqref{bimatrix-general}`. -/
theorem preempt_stronglyDominates_deter_genBimatrixPayoff4 {B c b C : ℝ}
    (hcB : c < 2 * B) (hbC : b < 2 * C) :
    Multiobjective.StronglyDominates
      (fun p ↦ genBimatrixPayoff4 B c b C p (fun _ ↦ 2))
      (fun p ↦ genBimatrixPayoff4 B c b C p (fun _ ↦ 0)) := by
  intro p
  fin_cases p <;> simp <;> linarith

end FourParameterGame

section TwoParameterReduction

/-- Reduced two-parameter payoff matrix $\bm{U}$ for Player 1 obtained from
`\eqref{bimatrix-general}` by setting $B = C$, $c = \alpha B$, and $b = \beta C$ and factoring out
$B$ (`main.tex:282-292`). -/
def genMatU (α β : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![2 - α, -(α - 1), -α],
    ![1, 0, -1],
    ![β, β - 1, -(2 - β)]]

/-- Definitional equality for `genMatU`. -/
theorem genMatU_def (α β : ℝ) :
    genMatU α β =
      ![![2 - α, -(α - 1), -α],
        ![1, 0, -1],
        ![β, β - 1, -(2 - β)]] :=
  rfl

@[simp] theorem genMatU_zero_zero (α β : ℝ) : genMatU α β 0 0 = 2 - α := rfl
@[simp] theorem genMatU_zero_one (α β : ℝ) : genMatU α β 0 1 = -(α - 1) := rfl
@[simp] theorem genMatU_zero_two (α β : ℝ) : genMatU α β 0 2 = -α := rfl
@[simp] theorem genMatU_one_zero (α β : ℝ) : genMatU α β 1 0 = 1 := rfl
@[simp] theorem genMatU_one_one (α β : ℝ) : genMatU α β 1 1 = 0 := rfl
@[simp] theorem genMatU_one_two (α β : ℝ) : genMatU α β 1 2 = -1 := rfl
@[simp] theorem genMatU_two_zero (α β : ℝ) : genMatU α β 2 0 = β := rfl
@[simp] theorem genMatU_two_one (α β : ℝ) : genMatU α β 2 1 = β - 1 := rfl
@[simp] theorem genMatU_two_two (α β : ℝ) : genMatU α β 2 2 = -(2 - β) := rfl

/-- Reduced two-parameter payoff matrix $\bm{V}$ for Player 2, given by the transpose of
`genMatU α β`. -/
def genMatV (α β : ℝ) (i j : Fin 3) : ℝ :=
  genMatU α β j i

/-- Definitional equality for `genMatV`. -/
theorem genMatV_def (α β : ℝ) :
    genMatV α β = fun i j ↦ genMatU α β j i :=
  rfl

/-- Entrywise transpose evaluation of `genMatV`. -/
@[simp]
theorem genMatV_apply (α β : ℝ) (i j : Fin 3) :
    genMatV α β i j = genMatU α β j i :=
  rfl

/-- Strategic-form utility profile for the reduced two-parameter counter-terrorism game
$(\bm{U}, \bm{V})$. -/
def genBimatrixPayoff2 (α β : ℝ) : Fin 2 → (Fin 2 → Fin 3) → ℝ :=
  fun p x ↦ if p = 0 then genMatU α β (x 0) (x 1) else genMatV α β (x 0) (x 1)

/-- Definitional equality for `genBimatrixPayoff2`. -/
theorem genBimatrixPayoff2_def (α β : ℝ) :
    genBimatrixPayoff2 α β =
      fun p x ↦ if p = 0 then genMatU α β (x 0) (x 1) else genMatV α β (x 0) (x 1) :=
  rfl

/-- Player 1's utility in `genBimatrixPayoff2`. -/
@[simp]
theorem genBimatrixPayoff2_zero (α β : ℝ) (x : Fin 2 → Fin 3) :
    genBimatrixPayoff2 α β 0 x = genMatU α β (x 0) (x 1) :=
  rfl

/-- Player 2's utility in `genBimatrixPayoff2`. -/
@[simp]
theorem genBimatrixPayoff2_one (α β : ℝ) (x : Fin 2 → Fin 3) :
    genBimatrixPayoff2 α β 1 x = genMatV α β (x 0) (x 1) :=
  rfl

/-- Exact factorization `genMatA4 B (α * B) (β * B) B = B • genMatU α β`. -/
theorem genMatA4_eq_mul_genMatU (B α β : ℝ) (i j : Fin 3) :
    genMatA4 B (α * B) (β * B) B i j = B * genMatU α β i j := by
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Exact factorization `genMatB4 B (α * B) (β * B) B = B • genMatV α β`. -/
theorem genMatB4_eq_mul_genMatV (B α β : ℝ) (i j : Fin 3) :
    genMatB4 B (α * B) (β * B) B i j = B * genMatV α β i j := by
  rw [genMatB4_eq_transpose, genMatV_apply, genMatA4_eq_mul_genMatU]

private theorem genMatU_lt_two_of_ne {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    {a : Fin 3} (ha : a ≠ 2) (j : Fin 3) :
    genMatU α β a j < genMatU α β 2 j := by
  fin_cases a
  · fin_cases j <;> simp <;> linarith
  · fin_cases j <;> simp <;> linarith
  · exact absurd rfl ha

/-- Under $1 < \alpha$ and $1 < \beta$, `(Deter, Deter)` (`fun _ ↦ 2`) is the unique pure Nash
equilibrium of `genBimatrixPayoff2 α β`. -/
theorem isNashEquilibrium_genBimatrixPayoff2_iff {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (x : Fin 2 → Fin 3) :
    GameTheory.IsNashEquilibrium (genBimatrixPayoff2 α β) x ↔ x = fun _ ↦ 2 := by
  constructor
  · intro hne
    have hneOn : GameTheory.IsNashEquilibriumOn (fun _ ↦ Set.univ)
        (genBimatrixPayoff2 α β) x :=
      GameTheory.isNashEquilibriumOn_univ_iff.mpr hne
    ext p
    by_contra hp
    have hp' : x p ≠ 2 := fun h ↦ hp (congrArg Fin.val h)
    have hdom : GameTheory.StrictlyDominatesOn (fun _ ↦ Set.univ)
        (genBimatrixPayoff2 α β) p 2 (x p) := by
      refine ⟨Set.mem_univ 2, Set.mem_univ (x p), fun y _ ↦ ?_⟩
      fin_cases p
      · simpa using genMatU_lt_two_of_ne hα hβ hp' (y 1)
      · simpa using genMatU_lt_two_of_ne hα hβ hp' (y 0)
    exact GameTheory.ne_of_isNashEquilibriumOn_of_strictlyDominatesOn hneOn hdom rfl
  · rintro rfl
    rw [GameTheory.isNashEquilibrium_iff]
    intro p y
    by_cases hy : y = 2
    · subst hy
      simp
    · fin_cases p
      · simpa using (genMatU_lt_two_of_ne hα hβ hy 2).le
      · simpa using (genMatU_lt_two_of_ne hα hβ hy 2).le

/-- Existence and uniqueness of the pure Nash equilibrium `(Deter, Deter)` in the reduced
two-parameter game. -/
theorem existsUnique_isNashEquilibrium_genBimatrixPayoff2 {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    ∃! x : Fin 2 → Fin 3, GameTheory.IsNashEquilibrium (genBimatrixPayoff2 α β) x :=
  ⟨fun _ ↦ 2, (isNashEquilibrium_genBimatrixPayoff2_iff hα hβ _).mpr rfl,
    fun _ hx ↦ (isNashEquilibrium_genBimatrixPayoff2_iff hα hβ _).mp hx⟩

/-- Payoff pair at `(Deter, Deter)` in the reduced two-parameter game (`main.tex:314`). -/
theorem genBimatrixPayoff2_deter_deter (α β : ℝ) :
    genBimatrixPayoff2 α β 0 (fun _ ↦ 2) = -(2 - β) ∧
      genBimatrixPayoff2 α β 1 (fun _ ↦ 2) = -(2 - β) :=
  ⟨rfl, rfl⟩

end TwoParameterReduction

section TUSolution

/-- For $0 < \alpha$ and $0 < \beta$, the lower-right cell `(2, 2)` is a pure saddle point of the
difference matrix $\bm{U} - \bm{V}$ (`main.tex:307-314`): Player 1 achieves at least
$(\bm{U} - \bm{V})_{2,2} = 0$ in row `2` and Player 2 holds Player 1 to at most `0` in column `2`
(equivalently, `(2, 2)` is a saddle point of $\bm{V} - \bm{U}$ in `IsSaddlePointOn`). -/
theorem isSaddlePointOn_genMatSub_two_two {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsSaddlePointOn Set.univ Set.univ (genMatV α β - genMatU α β) 2 2 ∧
      ∀ i j : Fin 3, (genMatU α β - genMatV α β) i 2 ≤ (genMatU α β - genMatV α β) 2 j := by
  have hrow : ∀ j : Fin 3, 0 ≤ (genMatU α β - genMatV α β) 2 j := by
    intro j
    fin_cases j <;> simp <;> linarith
  have hcol : ∀ i : Fin 3, (genMatU α β - genMatV α β) i 2 ≤ 0 := by
    intro i
    fin_cases i <;> simp <;> linarith
  refine ⟨fun i _ j _ ↦ ?_, fun i j ↦ (hcol i).trans (hrow j)⟩
  have hi : 0 ≤ (genMatV α β - genMatU α β) i 2 := by
    simpa [Pi.sub_apply] using neg_nonneg.mpr (hcol i)
  have hj : (genMatV α β - genMatU α β) 2 j ≤ 0 := by
    simpa [Pi.sub_apply] using neg_nonpos.mpr (hrow j)
  exact hj.trans hi

/-- The pure threat strategies $\bm{p}^* = \bm{q}^* = (0, 0, 1)^\top$ form a mixed saddle point
of $\bm{U} - \bm{V}$ with zero-sum value $\delta = 0$ (`main.tex:314`). -/
theorem isSaddlePointOn_matrixBilinearPayoff_genMatSub {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsSaddlePointOn Set.univ Set.univ
      (GameTheory.matrixBilinearPayoff (genMatV α β - genMatU α β))
      (Convexity.StdSimplex.single 2) (Convexity.StdSimplex.single 2) ∧
      ∀ (p q : Convexity.StdSimplex ℝ (Fin 3)),
        GameTheory.matrixBilinearPayoff (genMatU α β - genMatV α β) p
          (Convexity.StdSimplex.single 2) ≤ 0 ∧
        0 ≤ GameTheory.matrixBilinearPayoff (genMatU α β - genMatV α β)
          (Convexity.StdSimplex.single 2) q := by
  obtain ⟨hs, hij⟩ := isSaddlePointOn_genMatSub_two_two hα hβ
  have h00 : (genMatU α β - genMatV α β) 2 2 = 0 := by simp
  have hp_le : ∀ p : Convexity.StdSimplex ℝ (Fin 3),
      GameTheory.matrixBilinearPayoff (genMatU α β - genMatV α β) p
        (Convexity.StdSimplex.single 2) ≤ 0 := by
    intro p
    rw [GameTheory.matrixBilinearPayoff_single_right]
    exact Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (p.nonneg i) (h00 ▸ hij i 2)
  have hq_ge : ∀ q : Convexity.StdSimplex ℝ (Fin 3),
      0 ≤ GameTheory.matrixBilinearPayoff (genMatU α β - genMatV α β)
        (Convexity.StdSimplex.single 2) q := by
    intro q
    rw [GameTheory.matrixBilinearPayoff_single_left]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (h00 ▸ hij 2 j) (q.nonneg j)
  refine ⟨fun p _ q _ ↦ ?_, fun p q ↦ ⟨hp_le p, hq_ge q⟩⟩
  have h22 : (genMatV α β - genMatU α β) 2 2 = 0 := by simp
  have hleft : GameTheory.matrixBilinearPayoff (genMatV α β - genMatU α β)
      (Convexity.StdSimplex.single 2) q ≤ 0 := by
    rw [GameTheory.matrixBilinearPayoff_single_left]
    exact Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonpos_of_nonneg (h22 ▸ hs 2 (Set.mem_univ 2) j (Set.mem_univ j)) (q.nonneg j)
  have hright : 0 ≤ GameTheory.matrixBilinearPayoff (genMatV α β - genMatU α β)
      p (Convexity.StdSimplex.single 2) := by
    rw [GameTheory.matrixBilinearPayoff_single_right]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (p.nonneg i) (h22 ▸ hs i (Set.mem_univ i) 2 (Set.mem_univ 2))
  exact hleft.trans hright

/-- Disagreement payoff pair generated by threat strategies $\bm{p}^* = \bm{q}^* = (0, 0, 1)^\top$
(`main.tex:314`). -/
theorem tuDisagreement_genMat_single_two (α β : ℝ) :
    tuDisagreement (genMatU α β) (genMatV α β)
      (Convexity.StdSimplex.single 2) (Convexity.StdSimplex.single 2) =
      ![-(2 - β), -(2 - β)] := by
  ext k
  fin_cases k <;> simp [GameTheory.matrixBilinearPayoff_single_single]

/-- Under $\alpha < 2$ and $\beta < 2$, the maximal joint payoff of $(\bm{U}, \bm{V})$ is
$\sigma = 2(2 - \alpha)$, attained at `(Preempt, Preempt)` (`main.tex:315-321`). -/
theorem tuMaxSum_genMat {α β : ℝ} (hα₂ : α < 2) (hβ₂ : β < 2) :
    tuMaxSum (genMatU α β) (genMatV α β) = 2 * (2 - α) := by
  refine tuMaxSum_eq_of_le_of_exists (fun i j ↦ ?_) ⟨0, 0, by simp; ring⟩
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The TU midpoint solution for $\sigma = 2(2 - \alpha)$ and $\delta = 0$ is
$\bm{\varphi}^* = (2 - \alpha, 2 - \alpha)$, requiring no side payment (`main.tex:321-325`). -/
theorem tuMidpointSolution_genMat (α : ℝ) :
    tuMidpointSolution (2 * (2 - α)) 0 = ![2 - α, 2 - α] := by
  ext k
  fin_cases k <;> simp

/-- Rescaling the two-parameter TU solution $(2 - \alpha, 2 - \alpha)$ by $B$ with $c = \alpha B$
recovers $(2B - c, 2B - c)$ (`main.tex:325`). -/
theorem smul_tuMidpointSolution_genMat (B α : ℝ) :
    B • tuMidpointSolution (2 * (2 - α)) 0 = ![2 * B - α * B, 2 * B - α * B] := by
  ext k
  fin_cases k <;> simp <;> ring

end TUSolution

section NTUNashBargaining

private theorem ntuFeasibleSet_halfSpace_of_vertices {A B : Fin 3 → Fin 3 → ℝ} (a b c : ℝ)
    (hv : ∀ i j : Fin 3, a * A i j + b * B i j ≤ c)
    {x : Fin 2 → ℝ} (hx : x ∈ ntuFeasibleSet A B) :
    a * x 0 + b * x 1 ≤ c := by
  have hconv : Convex ℝ {y : Fin 2 → ℝ | a * y 0 + b * y 1 ≤ c} := by
    intro y₁ hy₁ y₂ hy₂ t₁ t₂ ht₁ ht₂ ht12
    rw [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
    calc
      a * (t₁ • y₁ + t₂ • y₂) 0 + b * (t₁ • y₁ + t₂ • y₂) 1
          = t₁ * (a * y₁ 0 + b * y₁ 1) + t₂ * (a * y₂ 0 + b * y₂ 1) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
      _ ≤ t₁ * c + t₂ * c := add_le_add (mul_le_mul_of_nonneg_left hy₁ ht₁)
            (mul_le_mul_of_nonneg_left hy₂ ht₂)
      _ = c := by linear_combination c * ht12
  refine convexHull_min ?_ hconv hx
  rintro _ ⟨⟨i, j⟩, rfl⟩
  simpa using hv i j

private theorem segment_mem_ntuFeasibleSet {A B : Fin 3 → Fin 3 → ℝ} {p q : Fin 2 → ℝ}
    (hp : p ∈ ntuFeasibleSet A B) (hq : q ∈ ntuFeasibleSet A B)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • p + t • q ∈ ntuFeasibleSet A B :=
  convex_ntuFeasibleSet A B hp hq (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- **Case 1 ($\alpha \le \beta$) supporting half-space for $P_1$** (`main.tex:334-388`): every
NTU-feasible payoff vector satisfies
$(\alpha + \beta - 2) u + 2 v \le (2 - \alpha)(\alpha + \beta)$. -/
theorem ntuFeasibleSet_genMat_le_P1 {α β : ℝ} (hα₁ : 1 < α) (hαβ : α ≤ β) (hβ₂ : β < 2)
    {x : Fin 2 → ℝ} (hx : x ∈ ntuFeasibleSet (genMatU α β) (genMatV α β)) :
    (α + β - 2) * x 0 + 2 * x 1 ≤ (2 - α) * (α + β) := by
  refine ntuFeasibleSet_halfSpace_of_vertices
    (α + β - 2) 2 ((2 - α) * (α + β)) (fun i j ↦ ?_) hx
  have hα₂ : α < 2 := lt_of_le_of_lt hαβ hβ₂
  have hβ₁ : 1 < β := lt_of_lt_of_le hα₁ hαβ
  fin_cases i <;> fin_cases j <;> simp <;>
    nlinarith [mul_pos (sub_pos.mpr hα₁) (sub_pos.mpr hα₂),
      mul_pos (sub_pos.mpr hα₁) (sub_pos.mpr hβ₂),
      mul_pos (sub_pos.mpr hβ₁) (sub_pos.mpr hβ₂),
      mul_pos (show 0 < α + β by linarith) (show 0 < 4 - α - β by linarith)]

/-- **Case 1 ($\alpha \le \beta$) supporting half-space for $P_2$** (`main.tex:334-392`): every
NTU-feasible payoff vector satisfies
$2 u + (\alpha + \beta - 2) v \le (2 - \alpha)(\alpha + \beta)$. -/
theorem ntuFeasibleSet_genMat_le_P2 {α β : ℝ} (hα₁ : 1 < α) (hαβ : α ≤ β) (hβ₂ : β < 2)
    {x : Fin 2 → ℝ} (hx : x ∈ ntuFeasibleSet (genMatU α β) (genMatV α β)) :
    2 * x 0 + (α + β - 2) * x 1 ≤ (2 - α) * (α + β) := by
  have hx' : ![x 1, x 0] ∈ ntuFeasibleSet (genMatU α β) (genMatV α β) := by
    have hswap : ∀ y ∈ ntuFeasibleSet (genMatU α β) (genMatV α β),
        ![y 1, y 0] ∈ ntuFeasibleSet (genMatU α β) (genMatV α β) := by
      have hconv : Convex ℝ {y : Fin 2 → ℝ |
          ![y 1, y 0] ∈ ntuFeasibleSet (genMatU α β) (genMatV α β)} := by
        intro y₁ hy₁ y₂ hy₂ t₁ t₂ ht₁ ht₂ ht12
        have heq : ![(t₁ • y₁ + t₂ • y₂) 1, (t₁ • y₁ + t₂ • y₂) 0] =
            t₁ • ![y₁ 1, y₁ 0] + t₂ • ![y₂ 1, y₂ 0] := by
          ext k
          fin_cases k <;> simp
        rw [Set.mem_ofPred_eq, heq]
        exact convex_ntuFeasibleSet _ _ hy₁ hy₂ ht₁ ht₂ ht12
      refine convexHull_min ?_ hconv
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simpa [genMatV_apply] using
        purePayoff_mem_ntuFeasibleSet (genMatU α β) (genMatV α β) j i
    exact hswap x hx
  have hP1 := ntuFeasibleSet_genMat_le_P1 hα₁ hαβ hβ₂ hx'
  simpa [add_comm] using hP1

/-- Every point on the Case 1 Pareto segment $P_1$ (`\eqref{P1}`, $-\alpha \le u \le 2 - \alpha$)
belongs to `ntuFeasibleSet (genMatU α β) (genMatV α β)`. -/
theorem segment_P1_mem_ntuFeasibleSet (α β u : ℝ) (hu₁ : -α ≤ u) (hu₂ : u ≤ 2 - α) :
    ![u, -((α + β - 2) / 2) * u + (2 - α) * (α + β) / 2] ∈
      ntuFeasibleSet (genMatU α β) (genMatV α β) := by
  have hp : ![-α, β] ∈ ntuFeasibleSet (genMatU α β) (genMatV α β) :=
    purePayoff_mem_ntuFeasibleSet (genMatU α β) (genMatV α β) 0 2
  have hq : ![2 - α, 2 - α] ∈ ntuFeasibleSet (genMatU α β) (genMatV α β) :=
    purePayoff_mem_ntuFeasibleSet (genMatU α β) (genMatV α β) 0 0
  have hseg := segment_mem_ntuFeasibleSet hp hq (t := (u + α) / 2) (by linarith) (by linarith)
  convert hseg using 1
  ext k
  fin_cases k <;> simp <;> ring

/-- Every point on the Case 1 Pareto segment $P_2$ (`\eqref{P2}`, $2 - \alpha \le u \le \beta$)
belongs to `ntuFeasibleSet (genMatU α β) (genMatV α β)`. -/
theorem segment_P2_mem_ntuFeasibleSet {α β u : ℝ} (hα₁ : 1 < α) (hβ₁ : 1 < β)
    (hu₁ : 2 - α ≤ u) (hu₂ : u ≤ β) :
    ![u, -(2 / (α + β - 2)) * u + (2 - α) * (α + β) / (α + β - 2)] ∈
      ntuFeasibleSet (genMatU α β) (genMatV α β) := by
  have hden : α + β - 2 ≠ 0 := by linarith
  have hp : ![2 - α, 2 - α] ∈ ntuFeasibleSet (genMatU α β) (genMatV α β) :=
    purePayoff_mem_ntuFeasibleSet (genMatU α β) (genMatV α β) 0 0
  have hq : ![β, -α] ∈ ntuFeasibleSet (genMatU α β) (genMatV α β) :=
    purePayoff_mem_ntuFeasibleSet (genMatU α β) (genMatV α β) 2 0
  have hseg := segment_mem_ntuFeasibleSet hp hq
    (t := (u - (2 - α)) / (α + β - 2))
    (div_nonneg (by linarith) (by linarith))
    ((div_le_one (by linarith)).mpr (by linarith))
  convert hseg using 1
  ext k
  fin_cases k <;> simp <;> field_simp [hden] <;> ring

/-- **Case 2 ($\alpha \ge \beta$) supporting half-space for $Q_1$** (`main.tex:466-469`): every
NTU-feasible payoff vector satisfies $(\alpha - 1) u + v \le \alpha (2 - \alpha)$. -/
theorem ntuFeasibleSet_genMat_le_Q1 {α β : ℝ} (hβ₁ : 1 < β) (hβα : β ≤ α) (hα₂ : α < 2)
    {x : Fin 2 → ℝ} (hx : x ∈ ntuFeasibleSet (genMatU α β) (genMatV α β)) :
    (α - 1) * x 0 + x 1 ≤ α * (2 - α) := by
  have h := ntuFeasibleSet_halfSpace_of_vertices
    (α - 1) 1 (α * (2 - α)) (fun i j ↦ ?_) hx
  · linarith
  · have hα₁ : 1 < α := lt_of_lt_of_le hβ₁ hβα
    have hβ₂ : β < 2 := lt_of_le_of_lt hβα hα₂
    fin_cases i <;> fin_cases j <;> simp <;>
      nlinarith [mul_pos (sub_pos.mpr hα₁) (sub_pos.mpr hα₂),
        mul_pos (sub_pos.mpr hβ₁) (sub_pos.mpr hβ₂),
        mul_le_mul_of_nonneg_right (show α - 1 ≤ 1 by linarith) (show 0 ≤ α + β - 2 by linarith)]

/-- **Case 2 ($\alpha \ge \beta$) supporting half-space for $Q_2$** (`main.tex:470-473`): every
NTU-feasible payoff vector satisfies $u + (\alpha - 1) v \le \alpha (2 - \alpha)$. -/
theorem ntuFeasibleSet_genMat_le_Q2 {α β : ℝ} (hβ₁ : 1 < β) (hβα : β ≤ α) (hα₂ : α < 2)
    {x : Fin 2 → ℝ} (hx : x ∈ ntuFeasibleSet (genMatU α β) (genMatV α β)) :
    x 0 + (α - 1) * x 1 ≤ α * (2 - α) := by
  have h := ntuFeasibleSet_halfSpace_of_vertices
    1 (α - 1) (α * (2 - α)) (fun i j ↦ ?_) hx
  · linarith
  · have hα₁ : 1 < α := lt_of_lt_of_le hβ₁ hβα
    have hβ₂ : β < 2 := lt_of_le_of_lt hβα hα₂
    fin_cases i <;> fin_cases j <;> simp <;>
      nlinarith [mul_pos (sub_pos.mpr hα₁) (sub_pos.mpr hα₂),
        mul_pos (sub_pos.mpr hβ₁) (sub_pos.mpr hβ₂),
        mul_le_mul_of_nonneg_right (show α - 1 ≤ 1 by linarith) (show 0 ≤ α + β - 2 by linarith)]

/-- **Case 2 ($\alpha \ge \beta$) supporting half-space for $Q_1^*$** (`main.tex:456-458`): every
NTU-feasible payoff vector satisfies $(\beta - 1) u + v \le \alpha + \beta - \alpha \beta$. -/
theorem ntuFeasibleSet_genMat_le_Q1Star {α β : ℝ} (hβ₁ : 1 < β) (hβα : β ≤ α) (hα₂ : α < 2)
    {x : Fin 2 → ℝ} (hx : x ∈ ntuFeasibleSet (genMatU α β) (genMatV α β)) :
    (β - 1) * x 0 + x 1 ≤ α + β - α * β := by
  have h := ntuFeasibleSet_halfSpace_of_vertices
    (β - 1) 1 (α + β - α * β) (fun i j ↦ ?_) hx
  · linarith
  · have hβ₂ : β < 2 := lt_of_le_of_lt hβα hα₂
    fin_cases i <;> fin_cases j <;> simp <;>
      nlinarith [mul_le_mul_of_nonneg_right (show α - 1 ≤ 1 by linarith)
          (show 0 ≤ β - 1 by linarith),
        mul_pos (sub_pos.mpr hβ₁) (sub_pos.mpr hβ₂),
        mul_pos (show 0 < α + β by linarith) (sub_pos.mpr hβ₂)]

/-- **Case 2 ($\alpha \ge \beta$) supporting half-space for $Q_2^*$** (`main.tex:460-462`): every
NTU-feasible payoff vector satisfies $u + (\beta - 1) v \le \alpha + \beta - \alpha \beta$. -/
theorem ntuFeasibleSet_genMat_le_Q2Star {α β : ℝ} (hβ₁ : 1 < β) (hβα : β ≤ α) (hα₂ : α < 2)
    {x : Fin 2 → ℝ} (hx : x ∈ ntuFeasibleSet (genMatU α β) (genMatV α β)) :
    x 0 + (β - 1) * x 1 ≤ α + β - α * β := by
  have h := ntuFeasibleSet_halfSpace_of_vertices
    1 (β - 1) (α + β - α * β) (fun i j ↦ ?_) hx
  · linarith
  · have hβ₂ : β < 2 := lt_of_le_of_lt hβα hα₂
    fin_cases i <;> fin_cases j <;> simp <;>
      nlinarith [mul_le_mul_of_nonneg_right (show α - 1 ≤ 1 by linarith)
          (show 0 ≤ β - 1 by linarith),
        mul_pos (sub_pos.mpr hβ₁) (sub_pos.mpr hβ₂),
        mul_pos (show 0 < α + β by linarith) (sub_pos.mpr hβ₂)]

/-- Every point on the Case 2 outer segment $Q_1^*$ (`\eqref{Q1*}`,
$-\alpha \le u \le -(\alpha - 1)$) belongs to `ntuFeasibleSet (genMatU α β) (genMatV α β)`. -/
theorem segment_Q1Star_mem_ntuFeasibleSet (α β u : ℝ) (hu₁ : -α ≤ u) (hu₂ : u ≤ -(α - 1)) :
    ![u, -(β - 1) * u + α + β - α * β] ∈ ntuFeasibleSet (genMatU α β) (genMatV α β) := by
  have hp : ![-α, β] ∈ ntuFeasibleSet (genMatU α β) (genMatV α β) :=
    purePayoff_mem_ntuFeasibleSet (genMatU α β) (genMatV α β) 0 2
  have hq : ![-(α - 1), 1] ∈ ntuFeasibleSet (genMatU α β) (genMatV α β) :=
    purePayoff_mem_ntuFeasibleSet (genMatU α β) (genMatV α β) 0 1
  have hseg := segment_mem_ntuFeasibleSet hp hq (t := u + α) (by linarith) (by linarith)
  convert hseg using 1
  ext k
  fin_cases k <;> simp <;> ring

/-- Every point on the Case 2 inner segment $Q_1$ (`\eqref{Q1}`,
$-(\alpha - 1) \le u \le 2 - \alpha$) belongs to `ntuFeasibleSet (genMatU α β) (genMatV α β)`. -/
theorem segment_Q1_mem_ntuFeasibleSet (α β u : ℝ) (hu₁ : -(α - 1) ≤ u) (hu₂ : u ≤ 2 - α) :
    ![u, -(α - 1) * u + α * (2 - α)] ∈ ntuFeasibleSet (genMatU α β) (genMatV α β) := by
  have hp : ![-(α - 1), 1] ∈ ntuFeasibleSet (genMatU α β) (genMatV α β) :=
    purePayoff_mem_ntuFeasibleSet (genMatU α β) (genMatV α β) 0 1
  have hq : ![2 - α, 2 - α] ∈ ntuFeasibleSet (genMatU α β) (genMatV α β) :=
    purePayoff_mem_ntuFeasibleSet (genMatU α β) (genMatV α β) 0 0
  have hseg := segment_mem_ntuFeasibleSet hp hq (t := u + α - 1) (by linarith) (by linarith)
  convert hseg using 1
  ext k
  fin_cases k <;> simp <;> ring

/-- Every point on the Case 2 inner segment $Q_2$ (`main.tex:472`, $2 - \alpha \le u \le 1$)
belongs to `ntuFeasibleSet (genMatU α β) (genMatV α β)`. -/
theorem segment_Q2_mem_ntuFeasibleSet {α β u : ℝ} (hα₁ : 1 < α) (hu₁ : 2 - α ≤ u) (hu₂ : u ≤ 1) :
    ![u, -(1 / (α - 1)) * u + α * (2 - α) / (α - 1)] ∈
      ntuFeasibleSet (genMatU α β) (genMatV α β) := by
  have hden : α - 1 ≠ 0 := by linarith
  have hp : ![2 - α, 2 - α] ∈ ntuFeasibleSet (genMatU α β) (genMatV α β) :=
    purePayoff_mem_ntuFeasibleSet (genMatU α β) (genMatV α β) 0 0
  have hq : ![1, -(α - 1)] ∈ ntuFeasibleSet (genMatU α β) (genMatV α β) :=
    purePayoff_mem_ntuFeasibleSet (genMatU α β) (genMatV α β) 1 0
  have hseg := segment_mem_ntuFeasibleSet hp hq
    (t := (u - (2 - α)) / (α - 1))
    (div_nonneg (by linarith) (by linarith))
    ((div_le_one (by linarith)).mpr (by linarith))
  convert hseg using 1
  ext k
  fin_cases k <;> simp <;> field_simp [hden] <;> ring

/-- Every point on the Case 2 outer segment $Q_2^*$ (`\eqref{Q2*}`, $1 \le u \le \beta$)
belongs to `ntuFeasibleSet (genMatU α β) (genMatV α β)`. -/
theorem segment_Q2Star_mem_ntuFeasibleSet {α β u : ℝ} (hβ₁ : 1 < β) (hu₁ : 1 ≤ u) (hu₂ : u ≤ β) :
    ![u, -(1 / (β - 1)) * u + (α + β - α * β) / (β - 1)] ∈
      ntuFeasibleSet (genMatU α β) (genMatV α β) := by
  have hden : β - 1 ≠ 0 := by linarith
  have hp : ![1, -(α - 1)] ∈ ntuFeasibleSet (genMatU α β) (genMatV α β) :=
    purePayoff_mem_ntuFeasibleSet (genMatU α β) (genMatV α β) 1 0
  have hq : ![β, -α] ∈ ntuFeasibleSet (genMatU α β) (genMatV α β) :=
    purePayoff_mem_ntuFeasibleSet (genMatU α β) (genMatV α β) 2 0
  have hseg := segment_mem_ntuFeasibleSet hp hq
    (t := (u - 1) / (β - 1))
    (div_nonneg (by linarith) (by linarith))
    ((div_le_one (by linarith)).mpr (by linarith))
  convert hseg using 1
  ext k
  fin_cases k <;> simp <;> field_simp [hden] <;> ring

/-- **Unified payoff sum bound**: for all $\alpha < 2$ and $\beta < 2$, every point
$x \in \mathrm{ntuFeasibleSet}(\bm{U}, \bm{V})$ satisfies $x_0 + x_1 \le 2(2 - \alpha)$. -/
theorem ntuFeasibleSet_genMat_sum_le {α β : ℝ} (hα₂ : α < 2) (hβ₂ : β < 2)
    {x : Fin 2 → ℝ} (hx : x ∈ ntuFeasibleSet (genMatU α β) (genMatV α β)) :
    x 0 + x 1 ≤ 2 * (2 - α) := by
  have h := ntuFeasibleSet_halfSpace_of_vertices 1 1 (2 * (2 - α)) (fun i j ↦ ?_) hx
  · linarith
  · fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- **1D quadratic maximization along $P_1$** (`main.tex:395-402`): for $u \le 2 - \alpha$,
$(u + 2 - \beta)(v_{P_1}(u) + 2 - \beta) \le (4 - \alpha - \beta)^2$, attained at $u = 2 - \alpha$.
-/
theorem max_nashProduct_segment_P1 {α β u : ℝ} (hα₁ : 1 < α) (hβ₁ : 1 < β) (hu : u ≤ 2 - α) :
    (u + 2 - β) * (-((α + β - 2) / 2) * u + (2 - α) * (α + β) / 2 + 2 - β) ≤
      (4 - α - β) ^ 2 := by
  have hid :
      (4 - α - β) ^ 2 -
        (u + 2 - β) * (-((α + β - 2) / 2) * u + (2 - α) * (α + β) / 2 + 2 - β) =
      ((4 - α - β) ^ 2 / 2) * ((2 - α) - u) +
        ((α + β - 2) / 2) * ((2 - α) - u) ^ 2 := by
    ring
  have h1 : 0 ≤ ((4 - α - β) ^ 2 / 2) * ((2 - α) - u) :=
    mul_nonneg (by positivity) (by linarith)
  have h2 : 0 ≤ ((α + β - 2) / 2) * ((2 - α) - u) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- **1D quadratic maximization along $P_2$** (`main.tex:403`): for $2 - \alpha \le u$,
$(u + 2 - \beta)(v_{P_2}(u) + 2 - \beta) \le (4 - \alpha - \beta)^2$, attained at $u = 2 - \alpha$.
-/
theorem max_nashProduct_segment_P2 {α β u : ℝ} (hα₁ : 1 < α) (hβ₁ : 1 < β) (hu : 2 - α ≤ u) :
    (u + 2 - β) * (-(2 / (α + β - 2)) * u + (2 - α) * (α + β) / (α + β - 2) + 2 - β) ≤
      (4 - α - β) ^ 2 := by
  have hden : α + β - 2 ≠ 0 := by linarith
  have hid :
      (4 - α - β) ^ 2 -
        (u + 2 - β) * (-(2 / (α + β - 2)) * u + (2 - α) * (α + β) / (α + β - 2) + 2 - β) =
      ((4 - α - β) ^ 2 / (α + β - 2)) * (u - (2 - α)) +
        (2 / (α + β - 2)) * (u - (2 - α)) ^ 2 := by
    field_simp [hden]
    ring
  have h1 : 0 ≤ ((4 - α - β) ^ 2 / (α + β - 2)) * (u - (2 - α)) :=
    mul_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (by linarith)
  have h2 : 0 ≤ (2 / (α + β - 2)) * (u - (2 - α)) ^ 2 :=
    mul_nonneg (div_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  linarith

/-- **1D quadratic maximization along $Q_1^*$** (`main.tex:464`): for $u \le -(\alpha - 1)$,
the Nash product along $Q_1^*$ is bounded by its value $(3 - \alpha - \beta)(3 - \beta)$ at
$u = -(\alpha - 1)$. -/
theorem max_nashProduct_segment_Q1Star {α β u : ℝ} (hα₁ : 1 < α) (hβ₁ : 1 < β) (hβ₂ : β < 2)
    (hu : u ≤ -(α - 1)) :
    (u + 2 - β) * (-(β - 1) * u + α + β - α * β + 2 - β) ≤
      (3 - α - β) * (3 - β) := by
  have hid :
      (3 - α - β) * (3 - β) -
        (u + 2 - β) * (-(β - 1) * u + α + β - α * β + 2 - β) =
      ((3 - β) * (2 - β) + α * (β - 1)) * (-(α - 1) - u) +
        (β - 1) * (-(α - 1) - u) ^ 2 := by
    ring
  have hcoeff : 0 < (3 - β) * (2 - β) + α * (β - 1) := by
    nlinarith [mul_pos (show 0 < 3 - β by linarith) (sub_pos.mpr hβ₂),
      mul_pos (show 0 < α by linarith) (sub_pos.mpr hβ₁)]
  have h1 : 0 ≤ ((3 - β) * (2 - β) + α * (β - 1)) * (-(α - 1) - u) :=
    mul_nonneg hcoeff.le (by linarith)
  have h2 : 0 ≤ (β - 1) * (-(α - 1) - u) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- **1D quadratic maximization along $Q_2^*$** (`main.tex:464`): for $1 \le u$,
the Nash product along $Q_2^*$ is bounded by its value $(3 - \beta)(3 - \alpha - \beta)$ at
$u = 1$. -/
theorem max_nashProduct_segment_Q2Star {α β u : ℝ} (hα₁ : 1 < α) (hβ₁ : 1 < β) (hβ₂ : β < 2)
    (hu : 1 ≤ u) :
    (u + 2 - β) * (-(1 / (β - 1)) * u + (α + β - α * β) / (β - 1) + 2 - β) ≤
      (3 - β) * (3 - α - β) := by
  have hden : β - 1 ≠ 0 := by linarith
  have hid :
      (3 - β) * (3 - α - β) -
        (u + 2 - β) * (-(1 / (β - 1)) * u + (α + β - α * β) / (β - 1) + 2 - β) =
      (((3 - β) * (2 - β) + α * (β - 1)) / (β - 1)) * (u - 1) +
        (1 / (β - 1)) * (u - 1) ^ 2 := by
    field_simp [hden]
    ring
  have hcoeff : 0 < (3 - β) * (2 - β) + α * (β - 1) := by
    nlinarith [mul_pos (show 0 < 3 - β by linarith) (sub_pos.mpr hβ₂),
      mul_pos (show 0 < α by linarith) (sub_pos.mpr hβ₁)]
  have h1 : 0 ≤ (((3 - β) * (2 - β) + α * (β - 1)) / (β - 1)) * (u - 1) :=
    mul_nonneg (div_nonneg hcoeff.le (by linarith)) (by linarith)
  have h2 : 0 ≤ (1 / (β - 1)) * (u - 1) ^ 2 :=
    mul_nonneg (div_nonneg zero_le_one (by linarith)) (sq_nonneg _)
  linarith

/-- **1D quadratic maximization along $Q_1$** (`main.tex:475`): for $u \le 2 - \alpha$,
$(u + 2 - \beta)(v_{Q_1}(u) + 2 - \beta) \le (4 - \alpha - \beta)^2$, attained at $u = 2 - \alpha$.
-/
theorem max_nashProduct_segment_Q1 {α β u : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (hβ₂ : β < 2)
    (hu : u ≤ 2 - α) :
    (u + 2 - β) * (-(α - 1) * u + α * (2 - α) + 2 - β) ≤ (4 - α - β) ^ 2 := by
  have hid :
      (4 - α - β) ^ 2 - (u + 2 - β) * (-(α - 1) * u + α * (2 - α) + 2 - β) =
      (4 - α - β) * (2 - α) * ((2 - α) - u) + (α - 1) * ((2 - α) - u) ^ 2 := by
    ring
  have h1 : 0 ≤ (4 - α - β) * (2 - α) * ((2 - α) - u) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h2 : 0 ≤ (α - 1) * ((2 - α) - u) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- **1D quadratic maximization along $Q_2$** (`main.tex:475-476`): for $2 - \alpha \le u$,
$(u + 2 - \beta)(v_{Q_2}(u) + 2 - \beta) \le (4 - \alpha - \beta)^2$, attained at $u = 2 - \alpha$.
-/
theorem max_nashProduct_segment_Q2 {α β u : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (hβ₂ : β < 2)
    (hu : 2 - α ≤ u) :
    (u + 2 - β) * (-(1 / (α - 1)) * u + α * (2 - α) / (α - 1) + 2 - β) ≤
      (4 - α - β) ^ 2 := by
  have hden : α - 1 ≠ 0 := by linarith
  have hid :
      (4 - α - β) ^ 2 -
        (u + 2 - β) * (-(1 / (α - 1)) * u + α * (2 - α) / (α - 1) + 2 - β) =
      ((4 - α - β) * (2 - α) / (α - 1)) * (u - (2 - α)) +
        (1 / (α - 1)) * (u - (2 - α)) ^ 2 := by
    field_simp [hden]
    ring
  have h1 : 0 ≤ ((4 - α - β) * (2 - α) / (α - 1)) * (u - (2 - α)) :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  have h2 : 0 ≤ (1 / (α - 1)) * (u - (2 - α)) ^ 2 :=
    mul_nonneg (div_nonneg zero_le_one (by linarith)) (sq_nonneg _)
  linarith

/-- Nash product of $(\bar{u}, \bar{v}) = (2 - \alpha, 2 - \alpha)$ relative to disagreement point
$(-(2 - \beta), -(2 - \beta))$ (`main.tex:475`). -/
theorem nashProduct_genMat_sol (α β : ℝ) :
    GameTheory.nashProduct ![-(2 - β), -(2 - β)] ![2 - α, 2 - α] = (4 - α - β) ^ 2 := by
  simp [GameTheory.nashProduct_def, Fin.prod_univ_two]
  ring

/-- **Unified Nash bargaining solution (`main.tex:330-476`)**: for all $1 < \alpha < 2$ and
$1 < \beta < 2$ (covering $\alpha < \beta$, $\alpha = \beta$, and $\alpha > \beta$),
$(\bar{u}, \bar{v}) = (2 - \alpha, 2 - \alpha)$ is a Nash bargaining solution of
`ntuFeasibleSet (genMatU α β) (genMatV α β)` with disagreement point
$(-(2 - \beta), -(2 - \beta))$. -/
theorem isNashBargainingSol_genMat {α β : ℝ} (hα₂ : α < 2) (hβ₂ : β < 2) :
    GameTheory.IsNashBargainingSol (ntuFeasibleSet (genMatU α β) (genMatV α β))
      ![-(2 - β), -(2 - β)] ![2 - α, 2 - α] := by
  rw [GameTheory.isNashBargainingSol_iff, GameTheory.mem_individuallyRationalSet_iff]
  refine ⟨⟨?_, fun k ↦ ?_⟩, fun y hy ↦ ?_⟩
  · exact purePayoff_mem_ntuFeasibleSet (genMatU α β) (genMatV α β) 0 0
  · fin_cases k <;> simp <;> linarith
  · rw [GameTheory.mem_individuallyRationalSet_iff] at hy
    have hy0 : -(2 - β) ≤ y 0 := by simpa using hy.2 0
    have hy1 : -(2 - β) ≤ y 1 := by simpa using hy.2 1
    have hsum : y 0 + y 1 ≤ 2 * (2 - α) := ntuFeasibleSet_genMat_sum_le hα₂ hβ₂ hy.1
    have ha : 0 ≤ y 0 + (2 - β) := by linarith
    have hb : 0 ≤ y 1 + (2 - β) := by linarith
    have hab : (y 0 + (2 - β)) + (y 1 + (2 - β)) ≤ 2 * (4 - α - β) := by linarith
    have hamgm : 4 * ((y 0 + (2 - β)) * (y 1 + (2 - β))) ≤
        ((y 0 + (2 - β)) + (y 1 + (2 - β))) ^ 2 := by
      nlinarith [sq_nonneg ((y 0 + (2 - β)) - (y 1 + (2 - β)))]
    have hsq : ((y 0 + (2 - β)) + (y 1 + (2 - β))) ^ 2 ≤ (2 * (4 - α - β)) ^ 2 := by
      nlinarith [add_nonneg ha hb, show 0 ≤ 2 * (4 - α - β) by linarith]
    rw [nashProduct_genMat_sol, GameTheory.nashProduct_def, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_neg_eq_add]
    linarith [show (2 * (4 - α - β)) ^ 2 = 4 * (4 - α - β) ^ 2 by ring]

/-- Functional value of `GameTheory.nashBargainingSol` on the reduced two-parameter
counter-terrorism game equals `![2 - α, 2 - α]` for all $\alpha < 2$ and $\beta < 2$. -/
theorem nashBargainingSol_genMat {α β : ℝ} (hα₂ : α < 2) (hβ₂ : β < 2) :
    GameTheory.nashBargainingSol (ntuFeasibleSet (genMatU α β) (genMatV α β))
      ![-(2 - β), -(2 - β)] = ![2 - α, 2 - α] := by
  have hprob : GameTheory.IsBargainingProblem (ntuFeasibleSet (genMatU α β) (genMatV α β))
      ![-(2 - β), -(2 - β)] := by
    refine isBargainingProblem_ntuFeasibleSet ⟨![2 - α, 2 - α],
      purePayoff_mem_ntuFeasibleSet (genMatU α β) (genMatV α β) 0 0, fun k ↦ ?_⟩
    fin_cases k <;> simp <;> linarith
  exact (hprob.isNashBargainingSol_iff_eq.mp (isNashBargainingSol_genMat hα₂ hβ₂)).symm

end NTUNashBargaining

section NTULambdaTransfer

/-- For all $1 < \alpha, \beta < 2$ and $\lambda > 0$, the pure threat pair `(2, 2)` is a saddle
point of the $\lambda$-transferred difference matrix $\lambda\bm{U} - \bm{V}$ (`main.tex:489-495`)
with zero-sum value $\delta(\lambda) = (1 - \lambda)(2 - \beta)$. -/
theorem isSaddlePointOn_lambdaTransfer_genMat {α β lam : ℝ} (hα₁ : 1 < α)
    (hβ₁ : 1 < β) (hlam : 0 < lam) :
    IsSaddlePointOn Set.univ Set.univ
      (GameTheory.matrixBilinearPayoff (genMatV α β - lambdaTransferMatrix lam (genMatU α β)))
      (Convexity.StdSimplex.single 2) (Convexity.StdSimplex.single 2) ∧
      ∀ (p q : Convexity.StdSimplex ℝ (Fin 3)),
        GameTheory.matrixBilinearPayoff (lambdaTransferMatrix lam (genMatU α β) - genMatV α β) p
          (Convexity.StdSimplex.single 2) ≤ (1 - lam) * (2 - β) ∧
        (1 - lam) * (2 - β) ≤ GameTheory.matrixBilinearPayoff
          (lambdaTransferMatrix lam (genMatU α β) - genMatV α β)
          (Convexity.StdSimplex.single 2) q := by
  have hrow : ∀ j : Fin 3,
      (1 - lam) * (2 - β) ≤ (lambdaTransferMatrix lam (genMatU α β) - genMatV α β) 2 j := by
    intro j
    fin_cases j <;> simp <;> linarith
  have hcol : ∀ i : Fin 3,
      (lambdaTransferMatrix lam (genMatU α β) - genMatV α β) i 2 ≤ (1 - lam) * (2 - β) := by
    intro i
    fin_cases i <;> simp <;>
      nlinarith [mul_pos hlam (show 0 < α + β - 2 by linarith),
        mul_pos hlam (sub_pos.mpr hβ₁)]
  have hp_le : ∀ p : Convexity.StdSimplex ℝ (Fin 3),
      GameTheory.matrixBilinearPayoff (lambdaTransferMatrix lam (genMatU α β) - genMatV α β) p
        (Convexity.StdSimplex.single 2) ≤ (1 - lam) * (2 - β) := by
    intro p
    rw [GameTheory.matrixBilinearPayoff_single_right]
    calc
      ∑ i : Fin 3, p.weights i * (lambdaTransferMatrix lam (genMatU α β) - genMatV α β) i 2
          ≤ ∑ i : Fin 3, p.weights i * ((1 - lam) * (2 - β)) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hcol i) (p.nonneg i)
      _ = (∑ i : Fin 3, p.weights i) * ((1 - lam) * (2 - β)) :=
            (Finset.sum_mul _ _ _).symm
      _ = (1 - lam) * (2 - β) := by rw [p.total_of_fintype, one_mul]
  have hq_ge : ∀ q : Convexity.StdSimplex ℝ (Fin 3),
      (1 - lam) * (2 - β) ≤ GameTheory.matrixBilinearPayoff
        (lambdaTransferMatrix lam (genMatU α β) - genMatV α β)
        (Convexity.StdSimplex.single 2) q := by
    intro q
    rw [GameTheory.matrixBilinearPayoff_single_left]
    calc
      (1 - lam) * (2 - β) = (∑ j : Fin 3, q.weights j) * ((1 - lam) * (2 - β)) := by
            rw [q.total_of_fintype, one_mul]
      _ = ∑ j : Fin 3, ((1 - lam) * (2 - β)) * q.weights j := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ ≤ ∑ j : Fin 3,
            (lambdaTransferMatrix lam (genMatU α β) - genMatV α β) 2 j * q.weights j :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hrow j) (q.nonneg j)
  refine ⟨fun p _ q _ ↦ ?_, fun p q ↦ ⟨hp_le p, hq_ge q⟩⟩
  have hneg_l : GameTheory.matrixBilinearPayoff
      (genMatV α β - lambdaTransferMatrix lam (genMatU α β))
      (Convexity.StdSimplex.single 2) q =
      -GameTheory.matrixBilinearPayoff (lambdaTransferMatrix lam (genMatU α β) - genMatV α β)
        (Convexity.StdSimplex.single 2) q := by
    simp only [GameTheory.matrixBilinearPayoff_single_left, Pi.sub_apply, genMatV_apply,
      lambdaTransferMatrix_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hneg_r : GameTheory.matrixBilinearPayoff
      (genMatV α β - lambdaTransferMatrix lam (genMatU α β))
      p (Convexity.StdSimplex.single 2) =
      -GameTheory.matrixBilinearPayoff (lambdaTransferMatrix lam (genMatU α β) - genMatV α β)
        p (Convexity.StdSimplex.single 2) := by
    simp only [GameTheory.matrixBilinearPayoff_single_right, Pi.sub_apply, genMatV_apply,
      lambdaTransferMatrix_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [hp_le p, hq_ge q]

/-- Zero-sum value $\delta(\lambda) = (1 - \lambda)(2 - \beta)$ of the $\lambda$-transferred
difference matrix at the saddle point `(2, 2)` (`main.tex:495`). -/
theorem matrixBilinearPayoff_lambdaTransfer_genMat_single_two (α β lam : ℝ) :
    GameTheory.matrixBilinearPayoff (lambdaTransferMatrix lam (genMatU α β) - genMatV α β)
      (Convexity.StdSimplex.single 2) (Convexity.StdSimplex.single 2) =
      (1 - lam) * (2 - β) := by
  simp [GameTheory.matrixBilinearPayoff_single_single]
  ring

/-- Auxiliary parameter inequality $\beta / (3 - \alpha) < \alpha$ for all $1 < \alpha, \beta < 2$
(`main.tex:508`). -/
theorem div_three_sub_lt_self {α β : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (hβ₂ : β < 2) :
    β / (3 - α) < α := by
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [mul_pos (sub_pos.mpr hα₁) (sub_pos.mpr hα₂)]

/-- **Exact characterization of $\sigma(\lambda) = (\lambda + 1)(2 - \alpha)$**
(`main.tex:497-515`): for $1 < \alpha, \beta < 2$ and $\lambda > 0$, the maximal transferred payoff
sum equals $(\lambda + 1)(2 - \alpha)$ if and only if
$(\alpha + \max(\alpha, \beta))/2 - 1 \le \lambda \le \min(1/(\alpha - 1), 2/(\alpha + \beta - 2))$.
-/
theorem tuMaxSum_lambdaTransfer_genMat_iff {α β lam : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (hβ₁ : 1 < β) (hβ₂ : β < 2) (hlam : 0 < lam) :
    tuMaxSum (lambdaTransferMatrix lam (genMatU α β)) (genMatV α β) = (lam + 1) * (2 - α) ↔
      (α + max α β) / 2 - 1 ≤ lam ∧ lam ≤ min (1 / (α - 1)) (2 / (α + β - 2)) := by
  have h00 : lambdaTransferMatrix lam (genMatU α β) 0 0 + genMatV α β 0 0 =
      (lam + 1) * (2 - α) := by
    simp
    ring
  constructor
  · intro hmax
    have h01 := hmax ▸ add_le_tuMaxSum (lambdaTransferMatrix lam (genMatU α β)) (genMatV α β) 0 1
    have h02 := hmax ▸ add_le_tuMaxSum (lambdaTransferMatrix lam (genMatU α β)) (genMatV α β) 0 2
    have h10 := hmax ▸ add_le_tuMaxSum (lambdaTransferMatrix lam (genMatU α β)) (genMatV α β) 1 0
    have h20 := hmax ▸ add_le_tuMaxSum (lambdaTransferMatrix lam (genMatU α β)) (genMatV α β) 2 0
    simp at h01 h02 h10 h20
    refine ⟨?_, le_min ?_ ?_⟩
    · rcases le_total α β with hαβ | hβα
      · rw [max_eq_right hαβ]
        linarith
      · rw [max_eq_left hβα]
        linarith
    · rw [le_div_iff₀ (by linarith)]
      linarith
    · rw [le_div_iff₀ (by linarith)]
      linarith
  · rintro ⟨hlow, hhigh⟩
    have hlow₁ : (α + α) / 2 - 1 ≤ lam :=
      le_trans (by linarith [le_max_left α β]) hlow
    have hlow₂ : (α + β) / 2 - 1 ≤ lam :=
      le_trans (by linarith [le_max_right α β]) hlow
    have hhigh₁ : lam * (α - 1) ≤ 1 :=
      (le_div_iff₀ (by linarith)).mp (le_trans hhigh (min_le_left _ _))
    have hhigh₂ : lam * (α + β - 2) ≤ 2 :=
      (le_div_iff₀ (by linarith)).mp (le_trans hhigh (min_le_right _ _))
    have h12 : 0 < (3 - α) * ((α + β) / 2 - 1) + 3 - α - β := by
      nlinarith [mul_pos (sub_pos.mpr hα₁) (sub_pos.mpr hα₂),
        mul_pos (sub_pos.mpr hα₂) (show 0 < β by linarith), sub_pos.mpr hβ₂]
    have h21 : lam * (α + β - 3) ≤ 1 := by
      have hlt : 2 * (α + β - 3) ≤ α + β - 2 := by linarith
      have hmul : lam * (2 * (α + β - 3)) ≤ lam * (α + β - 2) :=
        mul_le_mul_of_nonneg_left hlt hlam.le
      linarith
    refine tuMaxSum_eq_of_le_of_exists (fun i j ↦ ?_) ⟨0, 0, h00⟩
    fin_cases i <;> fin_cases j <;> simp
    · linarith
    · linarith
    · linarith
    · linarith
    · nlinarith [mul_pos hlam (sub_pos.mpr hα₂)]
    · nlinarith [mul_le_mul_of_nonneg_left hlow₂ (show 0 ≤ 3 - α by linarith)]
    · linarith
    · linarith
    · nlinarith [mul_pos (show 0 < lam + 1 by linarith) (show 0 < 4 - α - β by linarith)]

/-- Closed-form $\lambda$-transfer candidate payoff vector $\bm{\varphi}(\lambda)$ when
$\sigma(\lambda) = (\lambda + 1)(2 - \alpha)$ and $\delta(\lambda) = (1 - \lambda)(2 - \beta)$
(`main.tex:511-512`). -/
theorem lambdaTransferSolution_genMat_eq {α β lam : ℝ} (hlam : lam ≠ 0) :
    lambdaTransferSolution lam ((lam + 1) * (2 - α)) ((1 - lam) * (2 - β)) =
      ![(β - α) / 2 + (4 - α - β) / (2 * lam),
        (β - α) / 2 + (4 - α - β) * lam / 2] := by
  ext k
  fin_cases k <;> simp <;> field_simp [hlam] <;> ring

/-- At $\lambda = 1$, the $\lambda$-transfer candidate reduces to $(2 - \alpha, 2 - \alpha)$
(`main.tex:514`). -/
theorem lambdaTransferSolution_genMat_one (α β : ℝ) :
    lambdaTransferSolution 1 ((1 + 1) * (2 - α)) ((1 - 1) * (2 - β)) = ![2 - α, 2 - α] := by
  ext k
  fin_cases k <;> simp <;> ring

/-- **Global uniqueness of the $\lambda$-transfer parameter (`main.tex:504-515`)**: for all
$1 < \alpha, \beta < 2$ and all $\lambda > 0$, the $\lambda$-transfer candidate
$\bm{\varphi}(\lambda)$ lies in the NTU feasible payoff set if and only if $\lambda = 1$. -/
theorem lambdaTransferSolution_genMat_mem_ntuFeasibleSet_iff {α β lam : ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hβ₁ : 1 < β) (hβ₂ : β < 2) (hlam : 0 < lam) :
    lambdaTransferSolution lam
        (tuMaxSum (lambdaTransferMatrix lam (genMatU α β)) (genMatV α β))
        ((1 - lam) * (2 - β)) ∈ ntuFeasibleSet (genMatU α β) (genMatV α β) ↔
      lam = 1 := by
  constructor
  · intro hmem
    set σ := tuMaxSum (lambdaTransferMatrix lam (genMatU α β)) (genMatV α β)
    set δ := (1 - lam) * (2 - β)
    set φ := lambdaTransferSolution lam σ δ
    have hσ_lb : (lam + 1) * (2 - α) ≤ σ := by
      have h00 := add_le_tuMaxSum (lambdaTransferMatrix lam (genMatU α β)) (genMatV α β) 0 0
      simpa [σ, show lam * (2 - α) + (2 - α) = (lam + 1) * (2 - α) by ring] using h00
    have hsum : φ 0 + φ 1 ≤ 2 * (2 - α) :=
      ntuFeasibleSet_genMat_sum_le hα₂ hβ₂ hmem
    have h0 : φ 0 = (σ + δ) / (2 * lam) := rfl
    have h1 : φ 1 = (σ - δ) / 2 := rfl
    have hlin1 : (lam + 1) * ((4 - α - β) + lam * (β - α)) ≤ 2 * lam * (lam + 1) * φ 0 := by
      have hφ0 : 2 * lam * φ 0 = σ + δ := by
        rw [h0]
        field_simp [hlam.ne']
      have hid : (4 - α - β) + lam * (β - α) = (lam + 1) * (2 - α) + δ := by
        simp only [δ]
        ring
      nlinarith [show 0 < lam + 1 by linarith]
    have hlin2 :
        2 * lam * (lam + 1) * φ 0 ≤ 2 * lam * ((6 - 2 * α - β) - lam * (2 - β)) := by
      have hφ01 : 2 * lam * (φ 0 + φ 1) = (lam + 1) * (2 * lam * φ 0) - 2 * lam * δ := by
        rw [h0, h1]
        field_simp [hlam.ne']
        ring
      have hid : (6 - 2 * α - β) - lam * (2 - β) = 2 * (2 - α) + δ := by
        simp only [δ]
        ring
      nlinarith
    have hquad :
        2 * lam * ((6 - 2 * α - β) - lam * (2 - β)) -
          (lam + 1) * ((4 - α - β) + lam * (β - α)) =
        -(4 - α - β) * (lam - 1) ^ 2 := by
      ring
    have hsq_nonpos : (4 - α - β) * (lam - 1) ^ 2 ≤ 0 := by linarith
    have hsq_zero : (lam - 1) ^ 2 = 0 := by
      nlinarith [show 0 < 4 - α - β by linarith, sq_nonneg (lam - 1)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  · rintro rfl
    have hσ1 : tuMaxSum (lambdaTransferMatrix 1 (genMatU α β)) (genMatV α β) =
        (1 + 1) * (2 - α) := by
      rw [tuMaxSum_lambdaTransfer_genMat_iff hα₁ hα₂ hβ₁ hβ₂ zero_lt_one]
      refine ⟨?_, le_min ?_ ?_⟩
      · rcases le_total α β with hαβ | hβα
        · rw [max_eq_right hαβ]
          linarith
        · rw [max_eq_left hβα]
          linarith
      · rw [le_div_iff₀ (by linarith)]
        linarith
      · rw [le_div_iff₀ (by linarith)]
        linarith
    rw [hσ1, lambdaTransferSolution_genMat_one]
    exact purePayoff_mem_ntuFeasibleSet (genMatU α β) (genMatV α β) 0 0

end NTULambdaTransfer

end Papers.arxiv_2101_01079

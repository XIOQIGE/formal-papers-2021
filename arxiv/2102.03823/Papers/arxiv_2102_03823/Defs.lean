module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jacek Miȩkisz and Marek Bodnar,
"Evolution of populations with strategy-dependent time delays", arXiv:2102.03823 (v1),
https://arxiv.org/abs/2102.03823, published in Phys. Rev. E 103, 012414 (2021),
https://doi.org/10.1103/PhysRevE.103.012414. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-!
# Evolution of Populations with Strategy-Dependent Time Delays: Core Definitions

This module formalizes the foundational definitions, discrete-to-continuous derivation,
delay differential equation (DDE) systems, and stationary-state characterizations from
Section II ("Methods: A. Replicator dynamics" and "B. Stationary states") of
Jacek Miȩkisz and Marek Bodnar, *"Evolution of populations with strategy-dependent time delays"*
(`arXiv:2102.03823v1`), together with the concrete $2 \times 2$ payoff matrices studied in
Section III.

## Main declarations

* `Papers.arxiv_2102_03823.twoPlayerMatrix`,
  `Papers.arxiv_2102_03823.IsNonnegPayoffMatrix`: canonical `Matrix (Fin 2) (Fin 2) ℝ`
  constructor for symmetric $2 \times 2$ game payoff matrices with entries $a, b, c, d \in
  \mathbb{R}$ for strategies $C$ (index `0`) and $D$ (index `1`), and entrywise nonnegativity.
* `Papers.arxiv_2102_03823.stagHuntMatrix`, `Papers.arxiv_2102_03823.classicalStagHuntMatrix`,
  `Papers.arxiv_2102_03823.figureStagHuntMatrix`, `Papers.arxiv_2102_03823.snowdriftMatrix1`,
  `Papers.arxiv_2102_03823.snowdriftMatrix2`,
  `Papers.arxiv_2102_03823.prisonersDilemmaMatrix`:
  the concrete payoff matrices $U_1, U_2, U_3, U_4$ analyzed in Section III.
* `Papers.arxiv_2102_03823.payoffC`, `Papers.arxiv_2102_03823.payoffD`: average payoffs
  $U_C(x) = a x + b(1 - x)$ and $U_D(x) = c x + d(1 - x)$ (Eqs. (1) and (9)).
* `Papers.arxiv_2102_03823.discreteStepPopC`, `Papers.arxiv_2102_03823.discreteStepPopD`,
  `Papers.arxiv_2102_03823.discreteStepPopTotal`,
  `Papers.arxiv_2102_03823.discreteStepFreqC`:
  discrete-time $\varepsilon$-step delayed population update rules (Eqs. (2)–(3)) and frequency
  ratio.
* `Papers.arxiv_2102_03823.hasDerivAt_discreteStepFreqC_zero`,
  `Papers.arxiv_2102_03823.tendsto_discreteStepFreqC_sub_div`: continuum limit $\varepsilon \to 0$
  deriving the delayed replicator frequency equation (Eqs. (4)–(5)).
* `Papers.arxiv_2102_03823.maxDelay`, `Papers.arxiv_2102_03823.birthC`,
  `Papers.arxiv_2102_03823.birthD`, `Papers.arxiv_2102_03823.freqRHS`,
  `Papers.arxiv_2102_03823.popRHS`: right-hand sides of the coupled continuous-time DDE system
  (Eqs. (4)–(7)) for strategy frequency $x(t)$ and total population size $p(t)$.
* `Papers.arxiv_2102_03823.IsDelayedReplicatorSol`,
  `Papers.arxiv_2102_03823.IsComponentPopSol`: solution predicates for the coupled $(x, p)$ DDE
  system and the component $(p_C, p_D)$ DDE system with initial history on $[-\tau_M, 0]$ (Eq. (8)),
  linked by `IsComponentPopSol.isDelayedReplicatorSol` and
  `IsDelayedReplicatorSol.isComponentPopSol`.
* `Papers.arxiv_2102_03823.IsStationaryPopEigenvalue`,
  `Papers.arxiv_2102_03823.IsInteriorStationaryPair`, `Papers.arxiv_2102_03823.mixedNashFreq`,
  `Papers.arxiv_2102_03823.stationaryEigenvalue`, `Papers.arxiv_2102_03823.stationaryFun`:
  characteristic eigenvalue relation (Eq. (11)), interior stationary balance condition (Eq. (12)),
  equal-delay mixed Nash equilibrium $x^*$, explicit growth rate $\bar\lambda$, and the
  stationary state function $F(x)$ (Eq. (13)).
* `Papers.arxiv_2102_03823.isDelayedReplicatorSol_stationary`: Proposition 2 showing that a zero
  $\bar x$ of $F$ yields an exact exponential-growth stationary solution
  $(x(t), p(t)) = (\bar x, p_0 e^{\bar\lambda t})$ of the delayed replicator system.

## Source correspondence

* Payoff matrix $U$ (Section II.A, lines 140–155): `Matrix (Fin 2) (Fin 2) ℝ`,
  `Papers.arxiv_2102_03823.twoPlayerMatrix`, `Papers.arxiv_2102_03823.IsNonnegPayoffMatrix`.
* Concrete payoff matrices $U_1, U_2, U_3, U_4$ (Section III, lines 288, 327, 358, 372, 417, 448):
  `stagHuntMatrix`, `classicalStagHuntMatrix`, `figureStagHuntMatrix`, `snowdriftMatrix1`,
  `snowdriftMatrix2`, `prisonersDilemmaMatrix`.
* Equations (1) (``) and (9) (``): `payoffC`, `payoffD`.
* Equations (2) (``) and (3) (``): `discreteStepPopC`,
  `discreteStepPopD`, `discreteStepPopTotal`, `discreteStepPopTotal_eq_add`.
* Continuum limit to Equations (4) (``) and (5) (``):
  `discreteStepFreqC`, `hasDerivAt_discreteStepFreqC_zero`,
  `hasDerivAt_discreteStepFreqC_zero_eq_freqRHS`, `tendsto_discreteStepFreqC_sub_div`.
* Equations (4)–(8) (``, ``, ``, ``,
  ``): `maxDelay`, `birthC`, `birthD`, `freqRHS`, `popRHS`,
  `IsDelayedReplicatorSol`, `IsComponentPopSol`, `IsComponentPopSol.isDelayedReplicatorSol`,
  `IsDelayedReplicatorSol.hasDerivWithinAt_mul_C`,
  `IsDelayedReplicatorSol.hasDerivWithinAt_mul_D`, `IsDelayedReplicatorSol.isComponentPopSol`.
* Equations (10)–(12) (``, ``, ``):
  `IsStationaryPopEigenvalue`, `IsInteriorStationaryPair`, `hasDerivAt_exp_popRHS_iff`,
  `freqRHS_const_zero`, `freqRHS_const_one`, `freqRHS_const_exp_eq_zero_iff`,
  `isDelayedReplicatorSol_const_zero_exp`, `isDelayedReplicatorSol_const_one_exp`.
* Mixed Nash frequency $x^*$ for $\tau_C = \tau_D$ (Section II.B, lines 247–253):
  `mixedNashFreq`, `mixedNashFreq_mem_Ioo`,
  `isInteriorStationaryPair_same_delay_iff_eq_mixedNashFreq`.
* Equation (13) (``) and Proposition 2 (Section II.B, lines 254–275):
  `stationaryEigenvalue`, `stationaryFun`, `isInteriorStationaryPair_iff_eq_stationaryEigenvalue`,
  `isInteriorStationaryPair_and_isStationaryPopEigenvalue_iff`,
  `isDelayedReplicatorSol_stationary`.

## Formalization Notes

* In Section II.A, line 184, the prose writes `for i=A` when referring to strategy $i = C$, and
  Equation (5) (``, line 191) prints an extraneous closing parenthesis after
  $U_C(t - \tau_C)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_03823

/-! ### 1. Payoff matrices and concrete game matrices -/

/-- Canonical $2 \times 2$ real payoff matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ in
`Matrix (Fin 2) (Fin 2) ℝ`, with strategy $C$ at index `0` and strategy $D$ at index `1`. -/
def twoPlayerMatrix (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

/-- Definitional unfolding of `twoPlayerMatrix`. -/
theorem twoPlayerMatrix_def (a b c d : ℝ) :
    twoPlayerMatrix a b c d = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) := by rfl

@[simp, grind =]
theorem twoPlayerMatrix_zero_zero (a b c d : ℝ) : twoPlayerMatrix a b c d 0 0 = a := by rfl

@[simp, grind =]
theorem twoPlayerMatrix_zero_one (a b c d : ℝ) : twoPlayerMatrix a b c d 0 1 = b := by rfl

@[simp, grind =]
theorem twoPlayerMatrix_one_zero (a b c d : ℝ) : twoPlayerMatrix a b c d 1 0 = c := by rfl

@[simp, grind =]
theorem twoPlayerMatrix_one_one (a b c d : ℝ) : twoPlayerMatrix a b c d 1 1 = d := by rfl

/-- Every $2 \times 2$ real matrix equals `twoPlayerMatrix` applied to its four entries. -/
theorem eq_twoPlayerMatrix (U : Matrix (Fin 2) (Fin 2) ℝ) :
    U = twoPlayerMatrix (U 0 0) (U 0 1) (U 1 0) (U 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Predicate stating that all entries of a $2 \times 2$ payoff matrix are nonnegative. -/
def IsNonnegPayoffMatrix (U : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ i j : Fin 2, 0 ≤ U i j

/-- Definitional unfolding of `IsNonnegPayoffMatrix`. -/
theorem isNonnegPayoffMatrix_def (U : Matrix (Fin 2) (Fin 2) ℝ) :
    IsNonnegPayoffMatrix U = (∀ i j : Fin 2, 0 ≤ U i j) := by rfl

/-- Entrywise equivalence for `IsNonnegPayoffMatrix`. -/
theorem isNonnegPayoffMatrix_iff_forall (U : Matrix (Fin 2) (Fin 2) ℝ) :
    IsNonnegPayoffMatrix U ↔ ∀ i j : Fin 2, 0 ≤ U i j := by rfl

@[simp, grind =]
theorem isNonnegPayoffMatrix_iff (U : Matrix (Fin 2) (Fin 2) ℝ) :
    IsNonnegPayoffMatrix U ↔ 0 ≤ U 0 0 ∧ 0 ≤ U 0 1 ∧ 0 ≤ U 1 0 ∧ 0 ≤ U 1 1 := by
  constructor
  · intro h
    exact ⟨h 0 0, h 0 1, h 1 0, h 1 1⟩
  · rintro ⟨h00, h01, h10, h11⟩ i j
    fin_cases i <;> fin_cases j <;> assumption

/-- Arbitrary-entry nonnegativity extracted from `IsNonnegPayoffMatrix`. -/
theorem IsNonnegPayoffMatrix.apply {U : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsNonnegPayoffMatrix U) (i j : Fin 2) : 0 ≤ U i j := h i j

/-- Top-left entry ($a = U_{00}$) nonnegativity extracted from `IsNonnegPayoffMatrix`. -/
theorem IsNonnegPayoffMatrix.zero_zero {U : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsNonnegPayoffMatrix U) : 0 ≤ U 0 0 := h 0 0

/-- Top-right entry ($b = U_{01}$) nonnegativity extracted from `IsNonnegPayoffMatrix`. -/
theorem IsNonnegPayoffMatrix.zero_one {U : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsNonnegPayoffMatrix U) : 0 ≤ U 0 1 := h 0 1

/-- Bottom-left entry ($c = U_{10}$) nonnegativity extracted from `IsNonnegPayoffMatrix`. -/
theorem IsNonnegPayoffMatrix.one_zero {U : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsNonnegPayoffMatrix U) : 0 ≤ U 1 0 := h 1 0

/-- Bottom-right entry ($d = U_{11}$) nonnegativity extracted from `IsNonnegPayoffMatrix`. -/
theorem IsNonnegPayoffMatrix.one_one {U : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsNonnegPayoffMatrix U) : 0 ≤ U 1 1 := h 1 1

/-- General Stag-hunt payoff matrix $U_1 = \begin{pmatrix} a & 0 \\ \beta a & \beta a \end{pmatrix}$
parametrized by $a, \beta \in \mathbb{R}$. -/
def stagHuntMatrix (a β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  twoPlayerMatrix a 0 (β * a) (β * a)

/-- Definitional unfolding of `stagHuntMatrix`. -/
theorem stagHuntMatrix_def (a β : ℝ) :
    stagHuntMatrix a β = twoPlayerMatrix a 0 (β * a) (β * a) := by rfl

@[simp, grind =]
theorem stagHuntMatrix_zero_zero (a β : ℝ) : stagHuntMatrix a β 0 0 = a := by rfl

@[simp, grind =]
theorem stagHuntMatrix_zero_one (a β : ℝ) : stagHuntMatrix a β 0 1 = 0 := by rfl

@[simp, grind =]
theorem stagHuntMatrix_one_zero (a β : ℝ) : stagHuntMatrix a β 1 0 = β * a := by rfl

@[simp, grind =]
theorem stagHuntMatrix_one_one (a β : ℝ) : stagHuntMatrix a β 1 1 = β * a := by rfl

/-- The Stag-hunt payoff matrix `stagHuntMatrix a β` has nonnegative entries whenever
$a \ge 0$ and $\beta \ge 0$. -/
theorem stagHuntMatrix_nonneg {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) :
    IsNonnegPayoffMatrix (stagHuntMatrix a β) := by
  rw [isNonnegPayoffMatrix_iff]
  exact ⟨ha, le_rfl, mul_nonneg hβ ha, mul_nonneg hβ ha⟩

/-- Classical Stag-hunt payoff matrix with $a = 5$ and $\beta = 3 / 5$, namely
$\begin{pmatrix} 5 & 0 \\ 3 & 3 \end{pmatrix}$. -/
def classicalStagHuntMatrix : Matrix (Fin 2) (Fin 2) ℝ := stagHuntMatrix 5 (3 / 5)

/-- Definitional unfolding of `classicalStagHuntMatrix`. -/
theorem classicalStagHuntMatrix_def :
    classicalStagHuntMatrix = stagHuntMatrix 5 (3 / 5) := by rfl

@[simp, grind =]
theorem classicalStagHuntMatrix_zero_zero : classicalStagHuntMatrix 0 0 = 5 := by rfl

@[simp, grind =]
theorem classicalStagHuntMatrix_zero_one : classicalStagHuntMatrix 0 1 = 0 := by rfl

@[simp, grind =]
theorem classicalStagHuntMatrix_one_zero : classicalStagHuntMatrix 1 0 = 3 := by
  change (3 / 5 : ℝ) * 5 = 3; norm_num

@[simp, grind =]
theorem classicalStagHuntMatrix_one_one : classicalStagHuntMatrix 1 1 = 3 := by
  change (3 / 5 : ℝ) * 5 = 3; norm_num

/-- All entries of `classicalStagHuntMatrix` are nonnegative. -/
theorem classicalStagHuntMatrix_nonneg : IsNonnegPayoffMatrix classicalStagHuntMatrix :=
  stagHuntMatrix_nonneg (by norm_num) (by norm_num)

/-- Stag-hunt payoff matrix used in the Figure 1 caption with $a = 3$ and $\beta = 3 / 5$, namely
$\begin{pmatrix} 3 & 0 \\ 9/5 & 9/5 \end{pmatrix}$. -/
def figureStagHuntMatrix : Matrix (Fin 2) (Fin 2) ℝ := stagHuntMatrix 3 (3 / 5)

/-- Definitional unfolding of `figureStagHuntMatrix`. -/
theorem figureStagHuntMatrix_def : figureStagHuntMatrix = stagHuntMatrix 3 (3 / 5) := by rfl

@[simp, grind =]
theorem figureStagHuntMatrix_zero_zero : figureStagHuntMatrix 0 0 = 3 := by rfl

@[simp, grind =]
theorem figureStagHuntMatrix_zero_one : figureStagHuntMatrix 0 1 = 0 := by rfl

@[simp, grind =]
theorem figureStagHuntMatrix_one_zero : figureStagHuntMatrix 1 0 = 9 / 5 := by
  change (3 / 5 : ℝ) * 3 = 9 / 5; norm_num

@[simp, grind =]
theorem figureStagHuntMatrix_one_one : figureStagHuntMatrix 1 1 = 9 / 5 := by
  change (3 / 5 : ℝ) * 3 = 9 / 5; norm_num

/-- All entries of `figureStagHuntMatrix` are nonnegative. -/
theorem figureStagHuntMatrix_nonneg : IsNonnegPayoffMatrix figureStagHuntMatrix :=
  stagHuntMatrix_nonneg (by norm_num) (by norm_num)

/-- Classical Snowdrift payoff matrix $U_2 = \begin{pmatrix} 4 & 3 \\ 5 & 0 \end{pmatrix}$
(reward $5$, cost $2$). -/
def snowdriftMatrix1 : Matrix (Fin 2) (Fin 2) ℝ :=
  twoPlayerMatrix 4 3 5 0

/-- Definitional unfolding of `snowdriftMatrix1`. -/
theorem snowdriftMatrix1_def : snowdriftMatrix1 = twoPlayerMatrix 4 3 5 0 := by rfl

@[simp, grind =]
theorem snowdriftMatrix1_zero_zero : snowdriftMatrix1 0 0 = 4 := by rfl

@[simp, grind =]
theorem snowdriftMatrix1_zero_one : snowdriftMatrix1 0 1 = 3 := by rfl

@[simp, grind =]
theorem snowdriftMatrix1_one_zero : snowdriftMatrix1 1 0 = 5 := by rfl

@[simp, grind =]
theorem snowdriftMatrix1_one_one : snowdriftMatrix1 1 1 = 0 := by rfl

/-- All entries of `snowdriftMatrix1` are nonnegative. -/
theorem snowdriftMatrix1_nonneg : IsNonnegPayoffMatrix snowdriftMatrix1 := by
  simp

/-- Second Snowdrift payoff matrix $U_3 = \begin{pmatrix} 2 & 1/2 \\ 59/20 & 0 \end{pmatrix}$. -/
def snowdriftMatrix2 : Matrix (Fin 2) (Fin 2) ℝ :=
  twoPlayerMatrix 2 (1 / 2) (59 / 20) 0

/-- Definitional unfolding of `snowdriftMatrix2`. -/
theorem snowdriftMatrix2_def :
    snowdriftMatrix2 = twoPlayerMatrix 2 (1 / 2) (59 / 20) 0 := by rfl

@[simp, grind =]
theorem snowdriftMatrix2_zero_zero : snowdriftMatrix2 0 0 = 2 := by rfl

@[simp, grind =]
theorem snowdriftMatrix2_zero_one : snowdriftMatrix2 0 1 = 1 / 2 := by rfl

@[simp, grind =]
theorem snowdriftMatrix2_one_zero : snowdriftMatrix2 1 0 = 59 / 20 := by rfl

@[simp, grind =]
theorem snowdriftMatrix2_one_one : snowdriftMatrix2 1 1 = 0 := by rfl

/-- All entries of `snowdriftMatrix2` are nonnegative. -/
theorem snowdriftMatrix2_nonneg : IsNonnegPayoffMatrix snowdriftMatrix2 := by
  simp; norm_num

/-- Prisoner's Dilemma payoff matrix $U_4 = \begin{pmatrix} 3 & 0 \\ 5 & 1 \end{pmatrix}$. -/
def prisonersDilemmaMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  twoPlayerMatrix 3 0 5 1

/-- Definitional unfolding of `prisonersDilemmaMatrix`. -/
theorem prisonersDilemmaMatrix_def :
    prisonersDilemmaMatrix = twoPlayerMatrix 3 0 5 1 := by rfl

@[simp, grind =]
theorem prisonersDilemmaMatrix_zero_zero : prisonersDilemmaMatrix 0 0 = 3 := by rfl

@[simp, grind =]
theorem prisonersDilemmaMatrix_zero_one : prisonersDilemmaMatrix 0 1 = 0 := by rfl

@[simp, grind =]
theorem prisonersDilemmaMatrix_one_zero : prisonersDilemmaMatrix 1 0 = 5 := by rfl

@[simp, grind =]
theorem prisonersDilemmaMatrix_one_one : prisonersDilemmaMatrix 1 1 = 1 := by rfl

/-- All entries of `prisonersDilemmaMatrix` are nonnegative. -/
theorem prisonersDilemmaMatrix_nonneg : IsNonnegPayoffMatrix prisonersDilemmaMatrix := by
  simp

/-! ### 2. Average payoffs -/

/-- Average payoff $U_C(x) = U_{00} x + U_{01} (1 - x)$ of strategy $C$ when the population
fraction of $C$-players is $x \in \mathbb{R}$. -/
def payoffC (U : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) : ℝ :=
  U 0 0 * x + U 0 1 * (1 - x)

/-- Average payoff $U_D(x) = U_{10} x + U_{11} (1 - x)$ of strategy $D$ when the population
fraction of $C$-players is $x \in \mathbb{R}$. -/
def payoffD (U : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) : ℝ :=
  U 1 0 * x + U 1 1 * (1 - x)

/-- Definitional unfolding of `payoffC`. -/
theorem payoffC_def (U : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    payoffC U x = U 0 0 * x + U 0 1 * (1 - x) := by rfl

/-- Definitional unfolding of `payoffD`. -/
theorem payoffD_def (U : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    payoffD U x = U 1 0 * x + U 1 1 * (1 - x) := by rfl

/-- Slope-intercept form $U_C(x) = (U_{00} - U_{01}) x + U_{01}$ of `payoffC`. -/
theorem payoffC_eq_sub_mul_add (U : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    payoffC U x = (U 0 0 - U 0 1) * x + U 0 1 := by
  unfold payoffC; ring

/-- Slope-intercept form $U_D(x) = (U_{10} - U_{11}) x + U_{11}$ of `payoffD`. -/
theorem payoffD_eq_sub_mul_add (U : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    payoffD U x = (U 1 0 - U 1 1) * x + U 1 1 := by
  unfold payoffD; ring

@[simp, grind =]
theorem payoffC_twoPlayerMatrix (a b c d x : ℝ) :
    payoffC (twoPlayerMatrix a b c d) x = a * x + b * (1 - x) := by simp [payoffC]

@[simp, grind =]
theorem payoffD_twoPlayerMatrix (a b c d x : ℝ) :
    payoffD (twoPlayerMatrix a b c d) x = c * x + d * (1 - x) := by simp [payoffD]

@[simp, grind =]
theorem payoffC_zero (U : Matrix (Fin 2) (Fin 2) ℝ) : payoffC U 0 = U 0 1 := by simp [payoffC]

@[simp, grind =]
theorem payoffC_one (U : Matrix (Fin 2) (Fin 2) ℝ) : payoffC U 1 = U 0 0 := by simp [payoffC]

@[simp, grind =]
theorem payoffD_zero (U : Matrix (Fin 2) (Fin 2) ℝ) : payoffD U 0 = U 1 1 := by simp [payoffD]

@[simp, grind =]
theorem payoffD_one (U : Matrix (Fin 2) (Fin 2) ℝ) : payoffD U 1 = U 1 0 := by simp [payoffD]

@[simp, grind =]
theorem payoffC_stagHuntMatrix (a β x : ℝ) : payoffC (stagHuntMatrix a β) x = a * x := by
  simp [payoffC]

@[simp, grind =]
theorem payoffD_stagHuntMatrix (a β x : ℝ) : payoffD (stagHuntMatrix a β) x = β * a := by
  unfold payoffD; simp; ring

@[simp, grind =]
theorem payoffC_classicalStagHuntMatrix (x : ℝ) :
    payoffC classicalStagHuntMatrix x = 5 * x := by simp [classicalStagHuntMatrix]

@[simp, grind =]
theorem payoffD_classicalStagHuntMatrix (x : ℝ) :
    payoffD classicalStagHuntMatrix x = 3 := by simp [classicalStagHuntMatrix]

@[simp, grind =]
theorem payoffC_figureStagHuntMatrix (x : ℝ) : payoffC figureStagHuntMatrix x = 3 * x := by
  simp [figureStagHuntMatrix]

@[simp, grind =]
theorem payoffD_figureStagHuntMatrix (x : ℝ) : payoffD figureStagHuntMatrix x = 9 / 5 := by
  simp [figureStagHuntMatrix]; norm_num

@[simp, grind =]
theorem payoffC_snowdriftMatrix1 (x : ℝ) : payoffC snowdriftMatrix1 x = x + 3 := by
  unfold payoffC; simp; ring

@[simp, grind =]
theorem payoffD_snowdriftMatrix1 (x : ℝ) : payoffD snowdriftMatrix1 x = 5 * x := by
  unfold payoffD; simp

@[simp, grind =]
theorem payoffC_snowdriftMatrix2 (x : ℝ) :
    payoffC snowdriftMatrix2 x = (3 / 2) * x + 1 / 2 := by unfold payoffC; simp; ring

@[simp, grind =]
theorem payoffD_snowdriftMatrix2 (x : ℝ) :
    payoffD snowdriftMatrix2 x = (59 / 20) * x := by unfold payoffD; simp

@[simp, grind =]
theorem payoffC_prisonersDilemmaMatrix (x : ℝ) :
    payoffC prisonersDilemmaMatrix x = 3 * x := by unfold payoffC; simp

@[simp, grind =]
theorem payoffD_prisonersDilemmaMatrix (x : ℝ) :
    payoffD prisonersDilemmaMatrix x = 4 * x + 1 := by unfold payoffD; simp; ring

/-- The average payoff `payoffC U` is everywhere continuous. -/
theorem continuous_payoffC (U : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (payoffC U) := by
  unfold payoffC; fun_prop

/-- The average payoff `payoffD U` is everywhere continuous. -/
theorem continuous_payoffD (U : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (payoffD U) := by
  unfold payoffD; fun_prop

/-- The derivative of `payoffC U` at any $x \in \mathbb{R}$ is $U_{00} - U_{01}$. -/
theorem hasDerivAt_payoffC (U : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    HasDerivAt (payoffC U) (U 0 0 - U 0 1) x := by
  rw [show payoffC U = fun y ↦ (U 0 0 - U 0 1) * y + U 0 1 from
    funext (payoffC_eq_sub_mul_add U)]
  simpa using ((hasDerivAt_id x).const_mul (U 0 0 - U 0 1)).add_const (U 0 1)

/-- The derivative of `payoffD U` at any $x \in \mathbb{R}$ is $U_{10} - U_{11}$. -/
theorem hasDerivAt_payoffD (U : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    HasDerivAt (payoffD U) (U 1 0 - U 1 1) x := by
  rw [show payoffD U = fun y ↦ (U 1 0 - U 1 1) * y + U 1 1 from
    funext (payoffD_eq_sub_mul_add U)]
  simpa using ((hasDerivAt_id x).const_mul (U 1 0 - U 1 1)).add_const (U 1 1)

/-- If $U$ has nonnegative entries and $x \in [0, 1]$, then $U_C(x) \ge 0$. -/
theorem payoffC_nonneg {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : IsNonnegPayoffMatrix U)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : 0 ≤ payoffC U x :=
  add_nonneg (mul_nonneg hU.zero_zero hx.1) (mul_nonneg hU.zero_one (sub_nonneg.mpr hx.2))

/-- If $U$ has nonnegative entries and $x \in [0, 1]$, then $U_D(x) \ge 0$. -/
theorem payoffD_nonneg {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : IsNonnegPayoffMatrix U)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : 0 ≤ payoffD U x :=
  add_nonneg (mul_nonneg hU.one_zero hx.1) (mul_nonneg hU.one_one (sub_nonneg.mpr hx.2))

/-- If $U_{00} > 0$, $U_{01} \ge 0$, and $x \in (0, 1]$, then $U_C(x) > 0$. -/
theorem payoffC_pos_of_a_pos_Ioc {U : Matrix (Fin 2) (Fin 2) ℝ} (ha : 0 < U 0 0)
    (hb : 0 ≤ U 0 1) {x : ℝ} (hx : x ∈ Set.Ioc 0 1) : 0 < payoffC U x :=
  add_pos_of_pos_of_nonneg (mul_pos ha hx.1) (mul_nonneg hb (sub_nonneg.mpr hx.2))

/-- If $U_{00} > 0$, $U_{01} \ge 0$, and $x \in (0, 1)$, then $U_C(x) > 0$. -/
theorem payoffC_pos_of_a_pos {U : Matrix (Fin 2) (Fin 2) ℝ} (ha : 0 < U 0 0)
    (hb : 0 ≤ U 0 1) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < payoffC U x :=
  payoffC_pos_of_a_pos_Ioc ha hb ⟨hx.1, le_of_lt hx.2⟩

/-- If $U_{00} \ge 0$, $U_{01} > 0$, and $x \in [0, 1)$, then $U_C(x) > 0$. -/
theorem payoffC_pos_of_b_pos_Ico {U : Matrix (Fin 2) (Fin 2) ℝ} (ha : 0 ≤ U 0 0)
    (hb : 0 < U 0 1) {x : ℝ} (hx : x ∈ Set.Ico 0 1) : 0 < payoffC U x :=
  add_pos_of_nonneg_of_pos (mul_nonneg ha hx.1) (mul_pos hb (sub_pos.mpr hx.2))

/-- If $U_{00} \ge 0$, $U_{01} > 0$, and $x \in (0, 1)$, then $U_C(x) > 0$. -/
theorem payoffC_pos_of_b_pos {U : Matrix (Fin 2) (Fin 2) ℝ} (ha : 0 ≤ U 0 0)
    (hb : 0 < U 0 1) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < payoffC U x :=
  payoffC_pos_of_b_pos_Ico ha hb ⟨le_of_lt hx.1, hx.2⟩

/-- If $U_{00} > 0$, $U_{01} > 0$, and $x \in [0, 1]$, then $U_C(x) > 0$. -/
theorem payoffC_pos_of_Icc {U : Matrix (Fin 2) (Fin 2) ℝ} (ha : 0 < U 0 0)
    (hb : 0 < U 0 1) {x : ℝ} (hx : x ∈ Set.Icc 0 1) : 0 < payoffC U x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simpa using hb
  · exact payoffC_pos_of_a_pos_Ioc ha (le_of_lt hb) ⟨hx0, hx.2⟩

/-- If $U_{10} > 0$, $U_{11} \ge 0$, and $x \in (0, 1]$, then $U_D(x) > 0$. -/
theorem payoffD_pos_of_c_pos_Ioc {U : Matrix (Fin 2) (Fin 2) ℝ} (hc : 0 < U 1 0)
    (hd : 0 ≤ U 1 1) {x : ℝ} (hx : x ∈ Set.Ioc 0 1) : 0 < payoffD U x :=
  add_pos_of_pos_of_nonneg (mul_pos hc hx.1) (mul_nonneg hd (sub_nonneg.mpr hx.2))

/-- If $U_{10} > 0$, $U_{11} \ge 0$, and $x \in (0, 1)$, then $U_D(x) > 0$. -/
theorem payoffD_pos_of_c_pos {U : Matrix (Fin 2) (Fin 2) ℝ} (hc : 0 < U 1 0)
    (hd : 0 ≤ U 1 1) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < payoffD U x :=
  payoffD_pos_of_c_pos_Ioc hc hd ⟨hx.1, le_of_lt hx.2⟩

/-- If $U_{10} \ge 0$, $U_{11} > 0$, and $x \in [0, 1)$, then $U_D(x) > 0$. -/
theorem payoffD_pos_of_d_pos_Ico {U : Matrix (Fin 2) (Fin 2) ℝ} (hc : 0 ≤ U 1 0)
    (hd : 0 < U 1 1) {x : ℝ} (hx : x ∈ Set.Ico 0 1) : 0 < payoffD U x :=
  add_pos_of_nonneg_of_pos (mul_nonneg hc hx.1) (mul_pos hd (sub_pos.mpr hx.2))

/-- If $U_{10} \ge 0$, $U_{11} > 0$, and $x \in (0, 1)$, then $U_D(x) > 0$. -/
theorem payoffD_pos_of_d_pos {U : Matrix (Fin 2) (Fin 2) ℝ} (hc : 0 ≤ U 1 0)
    (hd : 0 < U 1 1) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < payoffD U x :=
  payoffD_pos_of_d_pos_Ico hc hd ⟨le_of_lt hx.1, hx.2⟩

/-- If $U_{10} > 0$, $U_{11} > 0$, and $x \in [0, 1]$, then $U_D(x) > 0$. -/
theorem payoffD_pos_of_Icc {U : Matrix (Fin 2) (Fin 2) ℝ} (hc : 0 < U 1 0)
    (hd : 0 < U 1 1) {x : ℝ} (hx : x ∈ Set.Icc 0 1) : 0 < payoffD U x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simpa using hd
  · exact payoffD_pos_of_c_pos_Ioc hc (le_of_lt hd) ⟨hx0, hx.2⟩

/-- For the Stag-hunt matrix $U_1(a, \beta)$ with $a > 0$, $U_C(x) > 0$ whenever $x > 0$. -/
theorem payoffC_stagHuntMatrix_pos {a β x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    0 < payoffC (stagHuntMatrix a β) x := by
  rw [payoffC_stagHuntMatrix]; exact mul_pos ha hx

/-- For the Stag-hunt matrix $U_1(a, \beta)$ with $a > 0$ and $\beta > 0$, $U_D(x) > 0$ for all
$x \in \mathbb{R}$. -/
theorem payoffD_stagHuntMatrix_pos {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (x : ℝ) :
    0 < payoffD (stagHuntMatrix a β) x := by
  rw [payoffD_stagHuntMatrix]; exact mul_pos hβ ha

/-- For `snowdriftMatrix1`, $U_C(x) > 0$ on $[0, 1]$. -/
theorem payoffC_snowdriftMatrix1_pos {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 < payoffC snowdriftMatrix1 x := payoffC_pos_of_Icc (by simp) (by simp) hx

/-- For `snowdriftMatrix1`, $U_D(x) > 0$ on $(0, 1)$. -/
theorem payoffD_snowdriftMatrix1_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    0 < payoffD snowdriftMatrix1 x := payoffD_pos_of_c_pos (by simp) (by simp) hx

/-- For `snowdriftMatrix2`, $U_C(x) > 0$ on $[0, 1]$. -/
theorem payoffC_snowdriftMatrix2_pos {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 < payoffC snowdriftMatrix2 x := payoffC_pos_of_Icc (by simp) (by simp) hx

/-- For `snowdriftMatrix2`, $U_D(x) > 0$ on $(0, 1)$. -/
theorem payoffD_snowdriftMatrix2_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    0 < payoffD snowdriftMatrix2 x := payoffD_pos_of_c_pos (by simp) (by simp) hx

/-- For `prisonersDilemmaMatrix`, $U_C(x) > 0$ on $(0, 1)$. -/
theorem payoffC_prisonersDilemmaMatrix_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    0 < payoffC prisonersDilemmaMatrix x := payoffC_pos_of_a_pos (by simp) (by simp) hx

/-- For `prisonersDilemmaMatrix`, $U_D(x) > 0$ on $[0, 1]$. -/
theorem payoffD_prisonersDilemmaMatrix_pos {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 < payoffD prisonersDilemmaMatrix x := payoffD_pos_of_Icc (by simp) (by simp) hx

/-! ### 3. Continuous-time DDE right-hand sides and discrete-to-continuous derivation -/

/-- Maximum time delay $\tau_M = \max\{\tau_C, \tau_D\}$ determining the initial history interval
$[-\tau_M, 0]$. -/
def maxDelay (τC τD : ℝ) : ℝ := max τC τD

/-- Definitional unfolding of `maxDelay`. -/
theorem maxDelay_def (τC τD : ℝ) : maxDelay τC τD = max τC τD := by rfl

@[simp]
theorem le_maxDelay_left (τC τD : ℝ) : τC ≤ maxDelay τC τD := le_max_left τC τD

@[simp]
theorem le_maxDelay_right (τC τD : ℝ) : τD ≤ maxDelay τC τD := le_max_right τC τD

/-- If $\tau_C \ge 0$, then `maxDelay τC τD ≥ 0`. -/
theorem maxDelay_nonneg_of_left {τC τD : ℝ} (hτC : 0 ≤ τC) : 0 ≤ maxDelay τC τD :=
  le_trans hτC (le_maxDelay_left τC τD)

/-- If $\tau_D \ge 0$, then `maxDelay τC τD ≥ 0`. -/
theorem maxDelay_nonneg_of_right {τC τD : ℝ} (hτD : 0 ≤ τD) : 0 ≤ maxDelay τC τD :=
  le_trans hτD (le_maxDelay_right τC τD)

/-- Delayed birth term $x(t - \tau_C) p(t - \tau_C) U_C(x(t - \tau_C))$ for strategy $C$ at time
$t$. -/
def birthC (U : Matrix (Fin 2) (Fin 2) ℝ) (τC : ℝ) (x p : ℝ → ℝ) (t : ℝ) : ℝ :=
  x (t - τC) * p (t - τC) * payoffC U (x (t - τC))

/-- Definitional unfolding of `birthC`. -/
theorem birthC_def (U : Matrix (Fin 2) (Fin 2) ℝ) (τC : ℝ) (x p : ℝ → ℝ) (t : ℝ) :
    birthC U τC x p t = x (t - τC) * p (t - τC) * payoffC U (x (t - τC)) := by rfl

/-- Delayed birth term $(1 - x(t - \tau_D)) p(t - \tau_D) U_D(x(t - \tau_D))$ for strategy $D$ at
time $t$. -/
def birthD (U : Matrix (Fin 2) (Fin 2) ℝ) (τD : ℝ) (x p : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - x (t - τD)) * p (t - τD) * payoffD U (x (t - τD))

/-- Definitional unfolding of `birthD`. -/
theorem birthD_def (U : Matrix (Fin 2) (Fin 2) ℝ) (τD : ℝ) (x p : ℝ → ℝ) (t : ℝ) :
    birthD U τD x p t = (1 - x (t - τD)) * p (t - τD) * payoffD U (x (t - τD)) := by rfl

/-- Right-hand side of the delayed replicator frequency differential equation
$\frac{dx}{dt} = \frac{\mathrm{birth}_C(t)(1 - x(t)) - \mathrm{birth}_D(t) x(t)}{p(t)}$. -/
def freqRHS (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (x p : ℝ → ℝ) (t : ℝ) : ℝ :=
  (birthC U τC x p t * (1 - x t) - birthD U τD x p t * x t) / p t

/-- Definitional unfolding of `freqRHS`. -/
theorem freqRHS_def (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (x p : ℝ → ℝ) (t : ℝ) :
    freqRHS U τC τD x p t =
      (birthC U τC x p t * (1 - x t) - birthD U τD x p t * x t) / p t := by rfl

/-- Right-hand side of the total population size delay differential equation
$\frac{dp}{dt} = -p(t) + (\mathrm{birth}_C(t) + \mathrm{birth}_D(t))$. -/
def popRHS (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (x p : ℝ → ℝ) (t : ℝ) : ℝ :=
  -p t + (birthC U τC x p t + birthD U τD x p t)

/-- Definitional unfolding of `popRHS`. -/
theorem popRHS_def (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (x p : ℝ → ℝ) (t : ℝ) :
    popRHS U τC τD x p t = -p t + (birthC U τC x p t + birthD U τD x p t) := by rfl

/-- Discrete-time $\varepsilon$-step evolution of the subpopulation size $p_C(t + \varepsilon)$:
$(1 - \varepsilon) p_C(t) + \varepsilon p_C(t - \tau_C) U_C(x(t - \tau_C))$. -/
def discreteStepPopC
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC ε : ℝ) (pC x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - ε) * pC t + ε * pC (t - τC) * payoffC U (x (t - τC))

/-- Definitional unfolding of `discreteStepPopC`. -/
theorem discreteStepPopC_def
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC ε : ℝ) (pC x : ℝ → ℝ) (t : ℝ) :
    discreteStepPopC U τC ε pC x t =
      (1 - ε) * pC t + ε * pC (t - τC) * payoffC U (x (t - τC)) := by rfl

@[simp, grind =]
theorem discreteStepPopC_zero
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC : ℝ) (pC x : ℝ → ℝ) (t : ℝ) :
    discreteStepPopC U τC 0 pC x t = pC t := by simp [discreteStepPopC]

/-- Discrete-time $\varepsilon$-step evolution of the subpopulation size $p_D(t + \varepsilon)$:
$(1 - \varepsilon) p_D(t) + \varepsilon p_D(t - \tau_D) U_D(x(t - \tau_D))$. -/
def discreteStepPopD
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τD ε : ℝ) (pD x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - ε) * pD t + ε * pD (t - τD) * payoffD U (x (t - τD))

/-- Definitional unfolding of `discreteStepPopD`. -/
theorem discreteStepPopD_def
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τD ε : ℝ) (pD x : ℝ → ℝ) (t : ℝ) :
    discreteStepPopD U τD ε pD x t =
      (1 - ε) * pD t + ε * pD (t - τD) * payoffD U (x (t - τD)) := by rfl

@[simp, grind =]
theorem discreteStepPopD_zero
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τD : ℝ) (pD x : ℝ → ℝ) (t : ℝ) :
    discreteStepPopD U τD 0 pD x t = pD t := by simp [discreteStepPopD]

/-- Discrete-time $\varepsilon$-step evolution of the total population size $p(t + \varepsilon)$. -/
def discreteStepPopTotal
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD ε : ℝ) (pC pD x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - ε) * (pC t + pD t) +
    ε * (pC (t - τC) * payoffC U (x (t - τC)) + pD (t - τD) * payoffD U (x (t - τD)))

/-- Definitional unfolding of `discreteStepPopTotal`. -/
theorem discreteStepPopTotal_def
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD ε : ℝ) (pC pD x : ℝ → ℝ) (t : ℝ) :
    discreteStepPopTotal U τC τD ε pC pD x t =
      (1 - ε) * (pC t + pD t) +
        ε * (pC (t - τC) * payoffC U (x (t - τC)) + pD (t - τD) * payoffD U (x (t - τD))) := by
  rfl

@[simp, grind =]
theorem discreteStepPopTotal_zero
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (pC pD x : ℝ → ℝ) (t : ℝ) :
    discreteStepPopTotal U τC τD 0 pC pD x t = pC t + pD t := by
  simp [discreteStepPopTotal]

/-- The total population after an $\varepsilon$-step equals the sum of the $C$ and $D$
subpopulations after an $\varepsilon$-step. -/
theorem discreteStepPopTotal_eq_add
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD ε : ℝ) (pC pD x : ℝ → ℝ) (t : ℝ) :
    discreteStepPopTotal U τC τD ε pC pD x t =
      discreteStepPopC U τC ε pC x t + discreteStepPopD U τD ε pD x t := by
  unfold discreteStepPopTotal discreteStepPopC discreteStepPopD; ring

/-- Discrete-time $\varepsilon$-step frequency $x(t + \varepsilon)$ of strategy $C$, defined as
the ratio of `discreteStepPopC` to `discreteStepPopTotal`. -/
def discreteStepFreqC
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD ε : ℝ) (pC pD x : ℝ → ℝ) (t : ℝ) : ℝ :=
  discreteStepPopC U τC ε pC x t / discreteStepPopTotal U τC τD ε pC pD x t

/-- Definitional unfolding of `discreteStepFreqC`. -/
theorem discreteStepFreqC_def
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD ε : ℝ) (pC pD x : ℝ → ℝ) (t : ℝ) :
    discreteStepFreqC U τC τD ε pC pD x t =
      discreteStepPopC U τC ε pC x t / discreteStepPopTotal U τC τD ε pC pD x t := by rfl

@[simp, grind =]
theorem discreteStepFreqC_zero
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (pC pD x : ℝ → ℝ) (t : ℝ) :
    discreteStepFreqC U τC τD 0 pC pD x t = pC t / (pC t + pD t) := by
  simp [discreteStepFreqC]

/-- Derivative with respect to $\varepsilon$ at $\varepsilon = 0$ of `discreteStepPopC`, giving the
continuous-time $C$-subpopulation rate of change. -/
theorem hasDerivAt_discreteStepPopC_zero
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC : ℝ) (pC x : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun ε ↦ discreteStepPopC U τC ε pC x t)
      (-pC t + pC (t - τC) * payoffC U (x (t - τC))) 0 := by
  have hrew : (fun ε ↦ discreteStepPopC U τC ε pC x t) =
      fun ε ↦ ε * (-pC t + pC (t - τC) * payoffC U (x (t - τC))) + pC t := by
    ext ε; unfold discreteStepPopC; ring
  rw [hrew]
  simpa using
    ((hasDerivAt_id (0 : ℝ)).mul_const
      (-pC t + pC (t - τC) * payoffC U (x (t - τC)))).add_const (pC t)

/-- Derivative with respect to $\varepsilon$ at $\varepsilon = 0$ of `discreteStepPopD`, giving the
continuous-time $D$-subpopulation rate of change. -/
theorem hasDerivAt_discreteStepPopD_zero
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τD : ℝ) (pD x : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun ε ↦ discreteStepPopD U τD ε pD x t)
      (-pD t + pD (t - τD) * payoffD U (x (t - τD))) 0 := by
  have hrew : (fun ε ↦ discreteStepPopD U τD ε pD x t) =
      fun ε ↦ ε * (-pD t + pD (t - τD) * payoffD U (x (t - τD))) + pD t := by
    ext ε; unfold discreteStepPopD; ring
  rw [hrew]
  simpa using
    ((hasDerivAt_id (0 : ℝ)).mul_const
      (-pD t + pD (t - τD) * payoffD U (x (t - τD)))).add_const (pD t)

/-- Derivative with respect to $\varepsilon$ at $\varepsilon = 0$ of `discreteStepPopTotal`, giving
the continuous-time total population rate of change. -/
theorem hasDerivAt_discreteStepPopTotal_zero
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (pC pD x : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun ε ↦ discreteStepPopTotal U τC τD ε pC pD x t)
      (-(pC t + pD t) +
        (pC (t - τC) * payoffC U (x (t - τC)) + pD (t - τD) * payoffD U (x (t - τD)))) 0 := by
  have hrew : (fun ε ↦ discreteStepPopTotal U τC τD ε pC pD x t) =
      fun ε ↦ discreteStepPopC U τC ε pC x t + discreteStepPopD U τD ε pD x t := by
    ext ε; exact discreteStepPopTotal_eq_add U τC τD ε pC pD x t
  rw [hrew]
  convert (hasDerivAt_discreteStepPopC_zero U τC pC x t).add
    (hasDerivAt_discreteStepPopD_zero U τD pD x t) using 1
  ring

/-- Continuum limit ($\varepsilon \to 0$ derivative at $\varepsilon = 0$) of the discrete-time
frequency update `discreteStepFreqC`, yielding the delayed frequency rate of change in component
form when $p(t) = p_C(t) + p_D(t) \neq 0$ and $x(t) = p_C(t) / p(t)$. -/
theorem hasDerivAt_discreteStepFreqC_zero
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (pC pD x p : ℝ → ℝ) (t : ℝ)
    (hp : p t = pC t + pD t) (hp0 : p t ≠ 0) (hx : x t = pC t / p t) :
    HasDerivAt (fun ε ↦ discreteStepFreqC U τC τD ε pC pD x t)
      ((pC (t - τC) * payoffC U (x (t - τC)) * (1 - x t) -
        pD (t - τD) * payoffD U (x (t - τD)) * x t) / p t) 0 := by
  have htot0 : discreteStepPopTotal U τC τD 0 pC pD x t ≠ 0 := by
    rw [discreteStepPopTotal_zero, ← hp]; exact hp0
  have hdiv : HasDerivAt (fun ε ↦ discreteStepFreqC U τC τD ε pC pD x t) _ 0 :=
    (hasDerivAt_discreteStepPopC_zero U τC pC x t).div
      (hasDerivAt_discreteStepPopTotal_zero U τC τD pC pD x t) htot0
  convert hdiv using 1
  rw [discreteStepPopC_zero, discreteStepPopTotal_zero, ← hp, hx]
  field_simp [hp0]; ring

/-- Continuum limit ($\varepsilon \to 0$ derivative at $\varepsilon = 0$) of `discreteStepFreqC`
expressed directly as `freqRHS U τC τD x p t` when $p_C$ and $p_D$ at the delayed times satisfy
$p_C(t - \tau_C) = x(t - \tau_C) p(t - \tau_C)$ and
$p_D(t - \tau_D) = (1 - x(t - \tau_D)) p(t - \tau_D)$. -/
theorem hasDerivAt_discreteStepFreqC_zero_eq_freqRHS
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (pC pD x p : ℝ → ℝ) (t : ℝ)
    (hp : p t = pC t + pD t) (hp0 : p t ≠ 0) (hx : x t = pC t / p t)
    (hpC : pC (t - τC) = x (t - τC) * p (t - τC))
    (hpD : pD (t - τD) = (1 - x (t - τD)) * p (t - τD)) :
    HasDerivAt (fun ε ↦ discreteStepFreqC U τC τD ε pC pD x t)
      (freqRHS U τC τD x p t) 0 := by
  convert hasDerivAt_discreteStepFreqC_zero U τC τD pC pD x p t hp hp0 hx using 1
  unfold freqRHS birthC birthD; rw [hpC, hpD]

/-- Difference-quotient limit
$\lim_{\varepsilon \to 0} \frac{x(t + \varepsilon) - x(t)}{\varepsilon}$
for `discreteStepFreqC`, proving the discrete-to-continuous derivation of the delayed frequency
equation. -/
theorem tendsto_discreteStepFreqC_sub_div
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (pC pD x p : ℝ → ℝ) (t : ℝ)
    (hp : p t = pC t + pD t) (hp0 : p t ≠ 0) (hx : x t = pC t / p t) :
    Filter.Tendsto (fun ε ↦ (discreteStepFreqC U τC τD ε pC pD x t - x t) / ε)
      (nhdsWithin 0 ({0}ᶜ))
      (nhds ((pC (t - τC) * payoffC U (x (t - τC)) * (1 - x t) -
        pD (t - τD) * payoffD U (x (t - τD)) * x t) / p t)) := by
  have hderiv := hasDerivAt_discreteStepFreqC_zero U τC τD pC pD x p t hp hp0 hx
  have h0 : discreteStepFreqC U τC τD 0 pC pD x t = x t := by
    rw [discreteStepFreqC_zero, ← hp, ← hx]
  rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv
  simpa [smul_eq_mul, div_eq_inv_mul, h0] using hderiv

/-- Difference-quotient limit
$\lim_{\varepsilon \to 0} \frac{x(t + \varepsilon) - x(t)}{\varepsilon} = \mathrm{freqRHS}(t)$
when the delayed subpopulations satisfy
$p_C(t - \tau_C) = x(t - \tau_C) p(t - \tau_C)$ and
$p_D(t - \tau_D) = (1 - x(t - \tau_D)) p(t - \tau_D)$. -/
theorem tendsto_discreteStepFreqC_sub_div_eq_freqRHS
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (pC pD x p : ℝ → ℝ) (t : ℝ)
    (hp : p t = pC t + pD t) (hp0 : p t ≠ 0) (hx : x t = pC t / p t)
    (hpC : pC (t - τC) = x (t - τC) * p (t - τC))
    (hpD : pD (t - τD) = (1 - x (t - τD)) * p (t - τD)) :
    Filter.Tendsto (fun ε ↦ (discreteStepFreqC U τC τD ε pC pD x t - x t) / ε)
      (nhdsWithin 0 ({0}ᶜ))
      (nhds (freqRHS U τC τD x p t)) := by
  convert tendsto_discreteStepFreqC_sub_div U τC τD pC pD x p t hp hp0 hx using 2
  unfold freqRHS birthC birthD; rw [hpC, hpD]

/-! ### 4. Solution predicates for the continuous-time DDE systems and bridge theorems -/

/-- Predicate stating that $(x, p)$ is a solution on $[0, \infty)$ of the coupled delayed
replicator system $\frac{dx}{dt} = \mathrm{freqRHS}(t)$, $\frac{dp}{dt} = \mathrm{popRHS}(t)$ with
initial history $(\varphi_x, \varphi_p)$ on $[-\tau_M, 0]$. -/
def IsDelayedReplicatorSol
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp x p : ℝ → ℝ) : Prop :=
  Set.EqOn x φx (Set.Icc (-maxDelay τC τD) 0) ∧
    Set.EqOn p φp (Set.Icc (-maxDelay τC τD) 0) ∧
    ContinuousOn x (Set.Ici (-maxDelay τC τD)) ∧
    ContinuousOn p (Set.Ici (-maxDelay τC τD)) ∧
    (∀ t ≥ 0, HasDerivWithinAt x (freqRHS U τC τD x p t) (Set.Ici 0) t) ∧
    (∀ t ≥ 0, HasDerivWithinAt p (popRHS U τC τD x p t) (Set.Ici 0) t)

/-- Definitional unfolding of `IsDelayedReplicatorSol`. -/
theorem isDelayedReplicatorSol_def
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp x p : ℝ → ℝ) :
    IsDelayedReplicatorSol U τC τD φx φp x p =
      (Set.EqOn x φx (Set.Icc (-maxDelay τC τD) 0) ∧
        Set.EqOn p φp (Set.Icc (-maxDelay τC τD) 0) ∧
        ContinuousOn x (Set.Ici (-maxDelay τC τD)) ∧
        ContinuousOn p (Set.Ici (-maxDelay τC τD)) ∧
        (∀ t ≥ 0, HasDerivWithinAt x (freqRHS U τC τD x p t) (Set.Ici 0) t) ∧
        (∀ t ≥ 0, HasDerivWithinAt p (popRHS U τC τD x p t) (Set.Ici 0) t)) := by rfl

@[simp, grind =]
theorem isDelayedReplicatorSol_iff
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φx φp x p : ℝ → ℝ) :
    IsDelayedReplicatorSol U τC τD φx φp x p ↔
      Set.EqOn x φx (Set.Icc (-maxDelay τC τD) 0) ∧
        Set.EqOn p φp (Set.Icc (-maxDelay τC τD) 0) ∧
        ContinuousOn x (Set.Ici (-maxDelay τC τD)) ∧
        ContinuousOn p (Set.Ici (-maxDelay τC τD)) ∧
        (∀ t ≥ 0, HasDerivWithinAt x (freqRHS U τC τD x p t) (Set.Ici 0) t) ∧
        (∀ t ≥ 0, HasDerivWithinAt p (popRHS U τC τD x p t) (Set.Ici 0) t) := by rfl

/-- Predicate stating that $(p_C, p_D)$ is a solution on $[0, \infty)$ of the component
subpopulation DDE system $\frac{dp_i}{dt} = -p_i(t) + p_i(t - \tau_i) U_i(x(t - \tau_i))$ with
initial history $(\varphi_C, \varphi_D)$ on $[-\tau_M, 0]$ and nonvanishing total population
$p_C(t) + p_D(t) \neq 0$ for $t \ge 0$. -/
def IsComponentPopSol
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φC φD pC pD : ℝ → ℝ) : Prop :=
  Set.EqOn pC φC (Set.Icc (-maxDelay τC τD) 0) ∧
    Set.EqOn pD φD (Set.Icc (-maxDelay τC τD) 0) ∧
    ContinuousOn pC (Set.Ici (-maxDelay τC τD)) ∧
    ContinuousOn pD (Set.Ici (-maxDelay τC τD)) ∧
    (∀ t ≥ 0, pC t + pD t ≠ 0) ∧
    (∀ t ≥ 0, HasDerivWithinAt pC
      (-pC t + pC (t - τC) * payoffC U (pC (t - τC) / (pC (t - τC) + pD (t - τC))))
      (Set.Ici 0) t) ∧
    (∀ t ≥ 0, HasDerivWithinAt pD
      (-pD t + pD (t - τD) * payoffD U (pC (t - τD) / (pC (t - τD) + pD (t - τD))))
      (Set.Ici 0) t)

/-- Definitional unfolding of `IsComponentPopSol`. -/
theorem isComponentPopSol_def
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φC φD pC pD : ℝ → ℝ) :
    IsComponentPopSol U τC τD φC φD pC pD =
      (Set.EqOn pC φC (Set.Icc (-maxDelay τC τD) 0) ∧
        Set.EqOn pD φD (Set.Icc (-maxDelay τC τD) 0) ∧
        ContinuousOn pC (Set.Ici (-maxDelay τC τD)) ∧
        ContinuousOn pD (Set.Ici (-maxDelay τC τD)) ∧
        (∀ t ≥ 0, pC t + pD t ≠ 0) ∧
        (∀ t ≥ 0, HasDerivWithinAt pC
          (-pC t + pC (t - τC) * payoffC U (pC (t - τC) / (pC (t - τC) + pD (t - τC))))
          (Set.Ici 0) t) ∧
        (∀ t ≥ 0, HasDerivWithinAt pD
          (-pD t + pD (t - τD) * payoffD U (pC (t - τD) / (pC (t - τD) + pD (t - τD))))
          (Set.Ici 0) t)) := by rfl

@[simp, grind =]
theorem isComponentPopSol_iff
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (φC φD pC pD : ℝ → ℝ) :
    IsComponentPopSol U τC τD φC φD pC pD ↔
      Set.EqOn pC φC (Set.Icc (-maxDelay τC τD) 0) ∧
        Set.EqOn pD φD (Set.Icc (-maxDelay τC τD) 0) ∧
        ContinuousOn pC (Set.Ici (-maxDelay τC τD)) ∧
        ContinuousOn pD (Set.Ici (-maxDelay τC τD)) ∧
        (∀ t ≥ 0, pC t + pD t ≠ 0) ∧
        (∀ t ≥ 0, HasDerivWithinAt pC
          (-pC t + pC (t - τC) * payoffC U (pC (t - τC) / (pC (t - τC) + pD (t - τC))))
          (Set.Ici 0) t) ∧
        (∀ t ≥ 0, HasDerivWithinAt pD
          (-pD t + pD (t - τD) * payoffD U (pC (t - τD) / (pC (t - τD) + pD (t - τD))))
          (Set.Ici 0) t) := by rfl

/-- Bridge theorem from component subpopulation dynamics to the coupled $(x, p)$ delayed
replicator system: if $(p_C, p_D)$ satisfies `IsComponentPopSol` and $p_C(s) + p_D(s) \neq 0$ on
$[-\tau_M, \infty)$, then $x(t) = p_C(t) / (p_C(t) + p_D(t))$ and $p(t) = p_C(t) + p_D(t)$ satisfy
`IsDelayedReplicatorSol`. -/
theorem IsComponentPopSol.isDelayedReplicatorSol
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ} {φC φD pC pD : ℝ → ℝ}
    (h : IsComponentPopSol U τC τD φC φD pC pD)
    (hp : ∀ s ≥ -maxDelay τC τD, pC s + pD s ≠ 0) :
    IsDelayedReplicatorSol U τC τD
      (fun t ↦ φC t / (φC t + φD t)) (fun t ↦ φC t + φD t)
      (fun t ↦ pC t / (pC t + pD t)) (fun t ↦ pC t + pD t) := by
  rcases h with ⟨hEqC, hEqD, hContC, hContD, hpPos, hDerivC, hDerivD⟩
  refine ⟨fun t ht ↦ by simp only [hEqC ht, hEqD ht],
    fun t ht ↦ by simp only [hEqC ht, hEqD ht],
    hContC.div (hContC.add hContD) (fun s hs ↦ hp s hs), hContC.add hContD, ?_, ?_⟩
  · intro t ht
    have htC : -maxDelay τC τD ≤ t - τC := by have := le_maxDelay_left τC τD; linarith
    have htD : -maxDelay τC τD ≤ t - τD := by have := le_maxDelay_right τC τD; linarith
    have hp_t : pC t + pD t ≠ 0 := hpPos t ht
    have hdiv := (hDerivC t ht).div ((hDerivC t ht).add (hDerivD t ht)) hp_t
    convert hdiv using 1
    unfold freqRHS birthC birthD
    dsimp only [Pi.add_apply]
    rw [div_mul_cancel₀ _ (hp _ htC),
      show (1 - pC (t - τD) / (pC (t - τD) + pD (t - τD))) * (pC (t - τD) + pD (t - τD)) =
        pD (t - τD) by rw [sub_mul, one_mul, div_mul_cancel₀ _ (hp _ htD)]; ring]
    field_simp [hp_t]; ring
  · intro t ht
    have htC : -maxDelay τC τD ≤ t - τC := by have := le_maxDelay_left τC τD; linarith
    have htD : -maxDelay τC τD ≤ t - τD := by have := le_maxDelay_right τC τD; linarith
    convert (hDerivC t ht).add (hDerivD t ht) using 1
    unfold popRHS birthC birthD
    dsimp only
    rw [div_mul_cancel₀ _ (hp _ htC),
      show (1 - pC (t - τD) / (pC (t - τD) + pD (t - τD))) * (pC (t - τD) + pD (t - τD)) =
        pD (t - τD) by rw [sub_mul, one_mul, div_mul_cancel₀ _ (hp _ htD)]; ring]
    ring

/-- Converse bridge theorem for the $C$-subpopulation: if $(x, p)$ satisfies
`IsDelayedReplicatorSol` with $p(t) \neq 0$ for $t \ge 0$, then $p_C(t) = x(t) p(t)$ satisfies the
component delay differential equation $\frac{dp_C}{dt} = -p_C(t) + \mathrm{birth}_C(t)$ on
$[0, \infty)$. -/
theorem IsDelayedReplicatorSol.hasDerivWithinAt_mul_C
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ} {φx φp x p : ℝ → ℝ}
    (h : IsDelayedReplicatorSol U τC τD φx φp x p)
    (hp : ∀ t ≥ 0, p t ≠ 0) {t : ℝ} (ht : t ≥ 0) :
    HasDerivWithinAt (fun s ↦ x s * p s)
      (-(x t * p t) + birthC U τC x p t) (Set.Ici 0) t := by
  have hp_t : p t ≠ 0 := hp t ht
  convert (h.2.2.2.2.1 t ht).mul (h.2.2.2.2.2 t ht) using 1
  unfold freqRHS popRHS; field_simp [hp_t]; ring

/-- Converse bridge theorem for the $D$-subpopulation: if $(x, p)$ satisfies
`IsDelayedReplicatorSol` with $p(t) \neq 0$ for $t \ge 0$, then $p_D(t) = (1 - x(t)) p(t)$
satisfies the component delay differential equation
$\frac{dp_D}{dt} = -p_D(t) + \mathrm{birth}_D(t)$ on $[0, \infty)$. -/
theorem IsDelayedReplicatorSol.hasDerivWithinAt_mul_D
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ} {φx φp x p : ℝ → ℝ}
    (h : IsDelayedReplicatorSol U τC τD φx φp x p)
    (hp : ∀ t ≥ 0, p t ≠ 0) {t : ℝ} (ht : t ≥ 0) :
    HasDerivWithinAt (fun s ↦ (1 - x s) * p s)
      (-((1 - x t) * p t) + birthD U τD x p t) (Set.Ici 0) t := by
  have hp_t : p t ≠ 0 := hp t ht
  have hxDeriv := (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (1 : ℝ)).sub (h.2.2.2.2.1 t ht)
  convert hxDeriv.mul (h.2.2.2.2.2 t ht) using 1
  unfold freqRHS popRHS; dsimp only [Pi.sub_apply]; field_simp [hp_t]; ring

/-- Full converse bridge theorem: if $(x, p)$ satisfies `IsDelayedReplicatorSol` with
$\tau_C \ge 0$ and $p(s) \neq 0$ on $[-\tau_M, \infty)$, then $p_C(t) = x(t) p(t)$ and
$p_D(t) = (1 - x(t)) p(t)$ satisfy `IsComponentPopSol`. -/
theorem IsDelayedReplicatorSol.isComponentPopSol
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ} {φx φp x p : ℝ → ℝ}
    (h : IsDelayedReplicatorSol U τC τD φx φp x p)
    (hτC : 0 ≤ τC) (hp : ∀ s ≥ -maxDelay τC τD, p s ≠ 0) :
    IsComponentPopSol U τC τD
      (fun t ↦ φx t * φp t) (fun t ↦ (1 - φx t) * φp t)
      (fun t ↦ x t * p t) (fun t ↦ (1 - x t) * p t) := by
  have hp_nonneg : ∀ t ≥ 0, p t ≠ 0 := fun t ht ↦
    hp t (by linarith [maxDelay_nonneg_of_left (τD := τD) hτC])
  refine ⟨fun t ht ↦ by simp only [h.1 ht, h.2.1 ht],
    fun t ht ↦ by simp only [h.1 ht, h.2.1 ht],
    h.2.2.1.mul h.2.2.2.1, (continuousOn_const.sub h.2.2.1).mul h.2.2.2.1,
    fun t ht ↦ by rw [show x t * p t + (1 - x t) * p t = p t by ring]; exact hp_nonneg t ht,
    ?_, ?_⟩
  · intro t ht
    have htC : -maxDelay τC τD ≤ t - τC := by have := le_maxDelay_left τC τD; linarith
    convert h.hasDerivWithinAt_mul_C hp_nonneg ht using 1
    unfold birthC
    rw [show x (t - τC) * p (t - τC) + (1 - x (t - τC)) * p (t - τC) = p (t - τC) by ring,
      mul_div_cancel_right₀ _ (hp _ htC)]
  · intro t ht
    have htD : -maxDelay τC τD ≤ t - τD := by have := le_maxDelay_right τC τD; linarith
    convert h.hasDerivWithinAt_mul_D hp_nonneg ht using 1
    unfold birthD
    rw [show x (t - τD) * p (t - τD) + (1 - x (t - τD)) * p (t - τD) = p (t - τD) by ring,
      mul_div_cancel_right₀ _ (hp _ htD)]

/-! ### 5. Stationary states, characteristic equation, and exponential population solutions -/

/-- Characteristic eigenvalue equation
$\mu + 1 = \bar x U_C(\bar x) e^{-\mu \tau_C} + (1 - \bar x) U_D(\bar x) e^{-\mu \tau_D}$
for the linear population DDE when strategy frequency is stationary at $x(t) = \bar x$. -/
def IsStationaryPopEigenvalue
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD xBar μ : ℝ) : Prop :=
  μ + 1 = xBar * payoffC U xBar * Real.exp (-μ * τC) +
    (1 - xBar) * payoffD U xBar * Real.exp (-μ * τD)

/-- Definitional unfolding of `IsStationaryPopEigenvalue`. -/
theorem isStationaryPopEigenvalue_def
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD xBar μ : ℝ) :
    IsStationaryPopEigenvalue U τC τD xBar μ =
      (μ + 1 = xBar * payoffC U xBar * Real.exp (-μ * τC) +
        (1 - xBar) * payoffD U xBar * Real.exp (-μ * τD)) := by rfl

@[simp, grind =]
theorem isStationaryPopEigenvalue_iff
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD xBar μ : ℝ) :
    IsStationaryPopEigenvalue U τC τD xBar μ ↔
      μ + 1 = xBar * payoffC U xBar * Real.exp (-μ * τC) +
        (1 - xBar) * payoffD U xBar * Real.exp (-μ * τD) := by rfl

/-- Delay-weighted payoff balance condition
$U_C(\bar x) e^{-\mu \tau_C} = U_D(\bar x) e^{-\mu \tau_D}$ characterizing interior stationary
states $\bar x \in (0, 1)$ with population growth rate $\mu$. -/
def IsInteriorStationaryPair
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD xBar μ : ℝ) : Prop :=
  payoffC U xBar * Real.exp (-μ * τC) = payoffD U xBar * Real.exp (-μ * τD)

/-- Definitional unfolding of `IsInteriorStationaryPair`. -/
theorem isInteriorStationaryPair_def
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD xBar μ : ℝ) :
    IsInteriorStationaryPair U τC τD xBar μ =
      (payoffC U xBar * Real.exp (-μ * τC) = payoffD U xBar * Real.exp (-μ * τD)) := by rfl

@[simp, grind =]
theorem isInteriorStationaryPair_iff
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD xBar μ : ℝ) :
    IsInteriorStationaryPair U τC τD xBar μ ↔
      payoffC U xBar * Real.exp (-μ * τC) = payoffD U xBar * Real.exp (-μ * τD) := by rfl

/-- Derivative of an exponential population profile $p(s) = p_0 e^{\mu s}$ at time $t$. -/
theorem hasDerivAt_exp_pop (p₀ μ t : ℝ) :
    HasDerivAt (fun s ↦ p₀ * Real.exp (μ * s)) (p₀ * μ * Real.exp (μ * t)) t := by
  have h1 : HasDerivAt (fun s ↦ μ * s) μ t := by simpa using (hasDerivAt_id t).const_mul μ
  convert h1.exp.const_mul p₀ using 1; ring

/-- Evaluation of `popRHS` for a constant frequency $x(s) = \bar x$ and an exponential population
profile $p(s) = p_0 e^{\mu s}$. -/
theorem popRHS_const_exp (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD xBar p₀ μ t : ℝ) :
    popRHS U τC τD (fun _ ↦ xBar) (fun s ↦ p₀ * Real.exp (μ * s)) t =
      p₀ * Real.exp (μ * t) *
        (xBar * payoffC U xBar * Real.exp (-μ * τC) +
          (1 - xBar) * payoffD U xBar * Real.exp (-μ * τD) - 1) := by
  unfold popRHS birthC birthD; dsimp only
  rw [show Real.exp (μ * (t - τC)) = Real.exp (μ * t) * Real.exp (-μ * τC) by
    rw [← Real.exp_add]; ring_nf,
    show Real.exp (μ * (t - τD)) = Real.exp (μ * t) * Real.exp (-μ * τD) by
      rw [← Real.exp_add]; ring_nf]
  ring

/-- For a nonzero initial population factor $p_0 \neq 0$ and constant frequency $x(s) = \bar x$,
the exponential function $p(s) = p_0 e^{\mu s}$ satisfies $\frac{dp}{dt} = \mathrm{popRHS}(t)$ at
time $t$ if and only if $\mu$ satisfies the characteristic equation `IsStationaryPopEigenvalue`. -/
theorem hasDerivAt_exp_popRHS_iff
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD xBar p₀ μ t : ℝ} (hp₀ : p₀ ≠ 0) :
    HasDerivAt (fun s ↦ p₀ * Real.exp (μ * s))
      (popRHS U τC τD (fun _ ↦ xBar) (fun s ↦ p₀ * Real.exp (μ * s)) t) t ↔
      IsStationaryPopEigenvalue U τC τD xBar μ := by
  have hbase := hasDerivAt_exp_pop p₀ μ t
  have hfactor : p₀ * Real.exp (μ * t) ≠ 0 := mul_ne_zero hp₀ (Real.exp_ne_zero (μ * t))
  constructor
  · intro h
    have heq := hbase.unique h
    rw [popRHS_const_exp] at heq
    have hcancel := mul_left_cancel₀ hfactor (show p₀ * Real.exp (μ * t) * μ =
      p₀ * Real.exp (μ * t) * (xBar * payoffC U xBar * Real.exp (-μ * τC) +
        (1 - xBar) * payoffD U xBar * Real.exp (-μ * τD) - 1) by linarith)
    rw [isStationaryPopEigenvalue_iff]; linarith
  · intro h
    rw [isStationaryPopEigenvalue_iff] at h
    convert hbase using 1
    rw [popRHS_const_exp, ← h]; ring

/-- The homogeneous all-$D$ state $x(s) = 0$ has identically zero frequency rate of change
`freqRHS` for any population profile $p$. -/
@[simp, grind =]
theorem freqRHS_const_zero (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (p : ℝ → ℝ) (t : ℝ) :
    freqRHS U τC τD (fun _ ↦ 0) p t = 0 := by simp [freqRHS, birthC, birthD]

/-- The homogeneous all-$C$ state $x(s) = 1$ has identically zero frequency rate of change
`freqRHS` for any population profile $p$. -/
@[simp, grind =]
theorem freqRHS_const_one (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD : ℝ) (p : ℝ → ℝ) (t : ℝ) :
    freqRHS U τC τD (fun _ ↦ 1) p t = 0 := by simp [freqRHS, birthC, birthD]

/-- For the homogeneous all-$D$ state $x = 0$, if $\mu$ satisfies `IsStationaryPopEigenvalue U τC
τD 0 μ` and $p_0 \neq 0$, then $(0, p_0 e^{\mu t})$ solves `IsDelayedReplicatorSol`. -/
theorem isDelayedReplicatorSol_const_zero_exp
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD p₀ μ : ℝ} (hp₀ : p₀ ≠ 0)
    (hpop : IsStationaryPopEigenvalue U τC τD 0 μ) :
    IsDelayedReplicatorSol U τC τD
      (fun _ ↦ 0) (fun t ↦ p₀ * Real.exp (μ * t))
      (fun _ ↦ 0) (fun t ↦ p₀ * Real.exp (μ * t)) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, continuousOn_const, by fun_prop,
    fun t _ ↦ by rw [freqRHS_const_zero]; exact hasDerivWithinAt_const t (Set.Ici 0) 0,
    fun t _ ↦ ((hasDerivAt_exp_popRHS_iff (t := t) hp₀).mpr hpop).hasDerivWithinAt⟩

/-- For the homogeneous all-$C$ state $x = 1$, if $\mu$ satisfies `IsStationaryPopEigenvalue U τC
τD 1 μ` and $p_0 \neq 0$, then $(1, p_0 e^{\mu t})$ solves `IsDelayedReplicatorSol`. -/
theorem isDelayedReplicatorSol_const_one_exp
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD p₀ μ : ℝ} (hp₀ : p₀ ≠ 0)
    (hpop : IsStationaryPopEigenvalue U τC τD 1 μ) :
    IsDelayedReplicatorSol U τC τD
      (fun _ ↦ 1) (fun t ↦ p₀ * Real.exp (μ * t))
      (fun _ ↦ 1) (fun t ↦ p₀ * Real.exp (μ * t)) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, continuousOn_const, by fun_prop,
    fun t _ ↦ by rw [freqRHS_const_one]; exact hasDerivWithinAt_const t (Set.Ici 0) 1,
    fun t _ ↦ ((hasDerivAt_exp_popRHS_iff (t := t) hp₀).mpr hpop).hasDerivWithinAt⟩

/-- Evaluation of `freqRHS` for a constant frequency $x(s) = \bar x$ and an exponential population
profile $p(s) = p_0 e^{\mu s}$ with $p_0 \neq 0$. -/
theorem freqRHS_const_exp
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD xBar : ℝ) {p₀ : ℝ} (hp₀ : p₀ ≠ 0) (μ t : ℝ) :
    freqRHS U τC τD (fun _ ↦ xBar) (fun s ↦ p₀ * Real.exp (μ * s)) t =
      xBar * (1 - xBar) *
        (payoffC U xBar * Real.exp (-μ * τC) - payoffD U xBar * Real.exp (-μ * τD)) := by
  unfold freqRHS birthC birthD; dsimp only
  rw [show Real.exp (μ * (t - τC)) = Real.exp (μ * t) * Real.exp (-μ * τC) by
    rw [← Real.exp_add]; ring_nf,
    show Real.exp (μ * (t - τD)) = Real.exp (μ * t) * Real.exp (-μ * τD) by
      rw [← Real.exp_add]; ring_nf]
  field_simp [hp₀, Real.exp_ne_zero (μ * t)]

/-- For an interior stationary frequency $\bar x \in (0, 1)$ and $p_0 \neq 0$, the frequency rate
of change `freqRHS` with $p(s) = p_0 e^{\mu s}$ vanishes if and only if $(\bar x, \mu)$ satisfies
`IsInteriorStationaryPair`. -/
theorem freqRHS_const_exp_eq_zero_iff
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD xBar p₀ μ t : ℝ}
    (hx : xBar ∈ Set.Ioo 0 1) (hp₀ : p₀ ≠ 0) :
    freqRHS U τC τD (fun _ ↦ xBar) (fun s ↦ p₀ * Real.exp (μ * s)) t = 0 ↔
      IsInteriorStationaryPair U τC τD xBar μ := by
  rw [freqRHS_const_exp U τC τD xBar hp₀ μ t, isInteriorStationaryPair_iff]
  have hprod : xBar * (1 - xBar) ≠ 0 := mul_ne_zero (ne_of_gt hx.1) (ne_of_gt (sub_pos.mpr hx.2))
  rw [mul_eq_zero, or_iff_right hprod, sub_eq_zero]

/-- Mixed Nash equilibrium frequency $x^* = \frac{b - d}{b - d + c - a}$ of the non-delayed
two-strategy game with payoff matrix $U$. -/
def mixedNashFreq (U : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (U 0 1 - U 1 1) / (U 0 1 - U 1 1 + U 1 0 - U 0 0)

/-- Definitional unfolding of `mixedNashFreq`. -/
theorem mixedNashFreq_def (U : Matrix (Fin 2) (Fin 2) ℝ) :
    mixedNashFreq U = (U 0 1 - U 1 1) / (U 0 1 - U 1 1 + U 1 0 - U 0 0) := by rfl

@[simp, grind =]
theorem mixedNashFreq_twoPlayerMatrix (a b c d : ℝ) :
    mixedNashFreq (twoPlayerMatrix a b c d) = (b - d) / (b - d + c - a) := by
  simp [mixedNashFreq]

@[simp, grind =]
theorem mixedNashFreq_stagHuntMatrix {a β : ℝ} (ha : a ≠ 0) :
    mixedNashFreq (stagHuntMatrix a β) = β := by
  rw [mixedNashFreq_def, stagHuntMatrix_zero_one, stagHuntMatrix_one_one,
    stagHuntMatrix_one_zero, stagHuntMatrix_zero_zero,
    show (0 : ℝ) - β * a = -(β * a) by ring, show -(β * a) + β * a - a = -a by ring,
    neg_div_neg_eq, mul_div_cancel_right₀ β ha]

@[simp, grind =]
theorem mixedNashFreq_classicalStagHuntMatrix :
    mixedNashFreq classicalStagHuntMatrix = 3 / 5 := by
  unfold classicalStagHuntMatrix; exact mixedNashFreq_stagHuntMatrix (by norm_num)

@[simp, grind =]
theorem mixedNashFreq_figureStagHuntMatrix :
    mixedNashFreq figureStagHuntMatrix = 3 / 5 := by
  unfold figureStagHuntMatrix; exact mixedNashFreq_stagHuntMatrix (by norm_num)

@[simp, grind =]
theorem mixedNashFreq_snowdriftMatrix1 :
    mixedNashFreq snowdriftMatrix1 = 3 / 4 := by
  unfold mixedNashFreq snowdriftMatrix1; simp; norm_num

@[simp, grind =]
theorem mixedNashFreq_snowdriftMatrix2 :
    mixedNashFreq snowdriftMatrix2 = 10 / 29 := by
  unfold mixedNashFreq snowdriftMatrix2; simp; norm_num

/-- When $d < b$ and $a < c$ (Snowdrift-type ordering, including $d < b < a < c$), the mixed Nash
equilibrium frequency `mixedNashFreq U` lies strictly inside $(0, 1)$. -/
theorem mixedNashFreq_mem_Ioo {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hdb : U 1 1 < U 0 1) (hac : U 0 0 < U 1 0) : mixedNashFreq U ∈ Set.Ioo 0 1 := by
  unfold mixedNashFreq
  have hbd : 0 < U 0 1 - U 1 1 := sub_pos.mpr hdb
  have hca : 0 < U 1 0 - U 0 0 := sub_pos.mpr hac
  have hdenom : 0 < U 0 1 - U 1 1 + U 1 0 - U 0 0 := by linarith
  refine ⟨div_pos hbd hdenom, ?_⟩
  rw [div_lt_one hdenom]; linarith

/-- When $b < d$ and $c < a$ (Stag-hunt-type ordering), the mixed Nash equilibrium frequency
`mixedNashFreq U` lies strictly inside $(0, 1)$. -/
theorem mixedNashFreq_mem_Ioo_of_stagHunt {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hbd : U 0 1 < U 1 1) (hca : U 1 0 < U 0 0) : mixedNashFreq U ∈ Set.Ioo 0 1 := by
  unfold mixedNashFreq
  have hnum_neg : U 0 1 - U 1 1 < 0 := sub_neg.mpr hbd
  have hca_neg : U 1 0 - U 0 0 < 0 := sub_neg.mpr hca
  have hdenom_neg : U 0 1 - U 1 1 + U 1 0 - U 0 0 < 0 := by linarith
  refine ⟨div_pos_of_neg_of_neg hnum_neg hdenom_neg, ?_⟩
  rw [div_lt_one_of_neg hdenom_neg]; linarith

/-- Payoff indifference $U_C(x) = U_D(x)$ holds if and only if $x = x^*$ whenever
$b - d + c - a \neq 0$. -/
theorem payoffC_eq_payoffD_iff_eq_mixedNashFreq
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hdenom : U 0 1 - U 1 1 + U 1 0 - U 0 0 ≠ 0) (x : ℝ) :
    payoffC U x = payoffD U x ↔ x = mixedNashFreq U := by
  rw [payoffC_def, payoffD_def, mixedNashFreq_def]
  constructor
  · intro h; exact (eq_div_iff hdenom).mpr (by linarith)
  · intro h; rw [h]; field_simp [hdenom]; ring

/-- For equal delays $\tau_C = \tau_D$, `IsInteriorStationaryPair` is equivalent to equality of
average payoffs $U_C(\bar x) = U_D(\bar x)$. -/
theorem isInteriorStationaryPair_same_delay_iff
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC xBar μ : ℝ) :
    IsInteriorStationaryPair U τC τC xBar μ ↔ payoffC U xBar = payoffD U xBar := by
  rw [isInteriorStationaryPair_iff]
  exact mul_right_cancel_iff_of_pos (Real.exp_pos (-μ * τC))

/-- For equal delays $\tau_C = \tau_D$ and payoff ordering $d < b$ and $a < c$, an interior
stationary pair satisfies `IsInteriorStationaryPair` if and only if $\bar x$ equals the mixed Nash
equilibrium frequency `mixedNashFreq U`. -/
theorem isInteriorStationaryPair_same_delay_iff_eq_mixedNashFreq
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hdb : U 1 1 < U 0 1) (hac : U 0 0 < U 1 0)
    (τC xBar μ : ℝ) :
    IsInteriorStationaryPair U τC τC xBar μ ↔ xBar = mixedNashFreq U := by
  rw [isInteriorStationaryPair_same_delay_iff]
  exact payoffC_eq_payoffD_iff_eq_mixedNashFreq (by linarith) xBar

/-- Stationary population growth rate
$\bar\lambda(x) = \frac{1}{\tau_C - \tau_D} \ln\left(\frac{U_C(x)}{U_D(x)}\right)$
associated with a stationary frequency $x$ when $\tau_C \neq \tau_D$. -/
def stationaryEigenvalue (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD x : ℝ) : ℝ :=
  (1 / (τC - τD)) * Real.log (payoffC U x / payoffD U x)

/-- Definitional unfolding of `stationaryEigenvalue`. -/
theorem stationaryEigenvalue_def (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD x : ℝ) :
    stationaryEigenvalue U τC τD x =
      (1 / (τC - τD)) * Real.log (payoffC U x / payoffD U x) := by rfl

/-- Stationary state function
$F(x) = \frac{1}{\tau_C - \tau_D} \ln\left(\frac{U_C(x)}{U_D(x)}\right) + 1 -
\frac{U_D(x)^{\tau_C / (\tau_C - \tau_D)}}{U_C(x)^{\tau_D / (\tau_C - \tau_D)}}$
whose zeros in $(0, 1)$ determine interior stationary frequencies when $\tau_C \neq \tau_D$. -/
def stationaryFun (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD x : ℝ) : ℝ :=
  (1 / (τC - τD)) * Real.log (payoffC U x / payoffD U x) + 1 -
    (payoffD U x) ^ (τC / (τC - τD)) / (payoffC U x) ^ (τD / (τC - τD))

/-- Definitional unfolding of `stationaryFun`. -/
theorem stationaryFun_def (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD x : ℝ) :
    stationaryFun U τC τD x =
      (1 / (τC - τD)) * Real.log (payoffC U x / payoffD U x) + 1 -
        (payoffD U x) ^ (τC / (τC - τD)) / (payoffC U x) ^ (τD / (τC - τD)) := by rfl

/-- Expression of `stationaryFun` in terms of `stationaryEigenvalue`. -/
theorem stationaryFun_eq_stationaryEigenvalue_add_one_sub
    (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD x : ℝ) :
    stationaryFun U τC τD x =
      stationaryEigenvalue U τC τD x + 1 -
        (payoffD U x) ^ (τC / (τC - τD)) / (payoffC U x) ^ (τD / (τC - τD)) := by rfl

/-- For $\tau_C \neq \tau_D$ and positive average payoffs $U_C(\bar x) > 0$, $U_D(\bar x) > 0$,
`IsInteriorStationaryPair` holds if and only if $\mu$ equals `stationaryEigenvalue U τC τD xBar`. -/
theorem isInteriorStationaryPair_iff_eq_stationaryEigenvalue
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD xBar μ : ℝ}
    (hτ : τC ≠ τD) (hC : 0 < payoffC U xBar) (hD : 0 < payoffD U xBar) :
    IsInteriorStationaryPair U τC τD xBar μ ↔ μ = stationaryEigenvalue U τC τD xBar := by
  rw [isInteriorStationaryPair_iff, stationaryEigenvalue_def]
  have hΔ : τC - τD ≠ 0 := sub_ne_zero.mpr hτ
  have hdiv_pos : 0 < payoffC U xBar / payoffD U xBar := div_pos hC hD
  constructor
  · intro h
    have hexp_eq : payoffC U xBar / payoffD U xBar = Real.exp (μ * (τC - τD)) := by
      have h1 : payoffC U xBar / payoffD U xBar = Real.exp (-μ * τD) / Real.exp (-μ * τC) := by
        rw [div_eq_div_iff (ne_of_gt hD) (Real.exp_ne_zero (-μ * τC))]; linarith
      rw [h1, ← Real.exp_sub]; ring_nf
    have hlog := congrArg Real.log hexp_eq
    rw [Real.log_exp] at hlog
    rw [hlog]; field_simp [hΔ]
  · intro h
    have hexp := congrArg Real.exp (show μ * (τC - τD) = Real.log (payoffC U xBar / payoffD U xBar)
      by rw [h]; field_simp [hΔ])
    rw [Real.exp_log hdiv_pos] at hexp
    have hexp2 : Real.exp (-μ * τD) / Real.exp (-μ * τC) = payoffC U xBar / payoffD U xBar := by
      rw [← Real.exp_sub]; convert hexp using 2; ring
    rw [div_eq_div_iff (Real.exp_ne_zero (-μ * τC)) (ne_of_gt hD)] at hexp2; linarith

/-- For $\tau_C \neq \tau_D$ and $U_C(\bar x) > 0$, $U_D(\bar x) > 0$, the delay-discounted payoff
$U_C(\bar x) e^{-\bar\lambda \tau_C}$ at $\bar\lambda = \mathrm{stationaryEigenvalue}$ equals the
fractional power ratio
$\frac{U_D(\bar x)^{\tau_C / (\tau_C - \tau_D)}}{U_C(\bar x)^{\tau_D / (\tau_C - \tau_D)}}$. -/
theorem payoffC_mul_exp_neg_stationaryEigenvalue
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD xBar : ℝ}
    (hτ : τC ≠ τD) (hC : 0 < payoffC U xBar) (hD : 0 < payoffD U xBar) :
    payoffC U xBar * Real.exp (-stationaryEigenvalue U τC τD xBar * τC) =
      (payoffD U xBar) ^ (τC / (τC - τD)) / (payoffC U xBar) ^ (τD / (τC - τD)) := by
  have hΔ : τC - τD ≠ 0 := sub_ne_zero.mpr hτ
  nth_rw 1 [← Real.exp_log hC]
  rw [← Real.exp_add, stationaryEigenvalue_def, Real.log_div (ne_of_gt hC) (ne_of_gt hD),
    Real.rpow_def_of_pos hD, Real.rpow_def_of_pos hC, ← Real.exp_sub]
  congr 1; field_simp [hΔ]; ring

/-- For $\tau_C \neq \tau_D$ and $U_C(\bar x) > 0$, $U_D(\bar x) > 0$, the delay-discounted payoff
$U_D(\bar x) e^{-\bar\lambda \tau_D}$ at $\bar\lambda = \mathrm{stationaryEigenvalue}$ equals the
fractional power ratio
$\frac{U_D(\bar x)^{\tau_C / (\tau_C - \tau_D)}}{U_C(\bar x)^{\tau_D / (\tau_C - \tau_D)}}$. -/
theorem payoffD_mul_exp_neg_stationaryEigenvalue
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD xBar : ℝ}
    (hτ : τC ≠ τD) (hC : 0 < payoffC U xBar) (hD : 0 < payoffD U xBar) :
    payoffD U xBar * Real.exp (-stationaryEigenvalue U τC τD xBar * τD) =
      (payoffD U xBar) ^ (τC / (τC - τD)) / (payoffC U xBar) ^ (τD / (τC - τD)) := by
  have hpair : IsInteriorStationaryPair U τC τD xBar (stationaryEigenvalue U τC τD xBar) :=
    (isInteriorStationaryPair_iff_eq_stationaryEigenvalue hτ hC hD).mpr rfl
  rw [← hpair]
  exact payoffC_mul_exp_neg_stationaryEigenvalue hτ hC hD

/-- For $\tau_C \neq \tau_D$ and $U_C(\bar x) > 0$, $U_D(\bar x) > 0$, the growth rate
$\bar\lambda = \mathrm{stationaryEigenvalue}$ satisfies `IsStationaryPopEigenvalue` if and only if
`stationaryFun U τC τD xBar = 0`. -/
theorem isStationaryPopEigenvalue_stationaryEigenvalue_iff
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD xBar : ℝ}
    (hτ : τC ≠ τD) (hC : 0 < payoffC U xBar) (hD : 0 < payoffD U xBar) :
    IsStationaryPopEigenvalue U τC τD xBar (stationaryEigenvalue U τC τD xBar) ↔
      stationaryFun U τC τD xBar = 0 := by
  rw [isStationaryPopEigenvalue_iff, stationaryFun_eq_stationaryEigenvalue_add_one_sub,
    show xBar * payoffC U xBar * Real.exp (-stationaryEigenvalue U τC τD xBar * τC) =
      xBar * (payoffC U xBar * Real.exp (-stationaryEigenvalue U τC τD xBar * τC)) by ring,
    show (1 - xBar) * payoffD U xBar * Real.exp (-stationaryEigenvalue U τC τD xBar * τD) =
      (1 - xBar) * (payoffD U xBar * Real.exp (-stationaryEigenvalue U τC τD xBar * τD)) by ring,
    payoffC_mul_exp_neg_stationaryEigenvalue hτ hC hD,
    payoffD_mul_exp_neg_stationaryEigenvalue hτ hC hD]
  constructor <;> intro h <;> linarith

/-- Complete algebraic characterization of interior stationary states for $\tau_C \neq \tau_D$ and
$U_C(\bar x) > 0$, $U_D(\bar x) > 0$: $(\bar x, \mu)$ satisfies both `IsInteriorStationaryPair` and
`IsStationaryPopEigenvalue` if and only if $\mu = \mathrm{stationaryEigenvalue}(\bar x)$ and
$F(\bar x) = 0$. -/
theorem isInteriorStationaryPair_and_isStationaryPopEigenvalue_iff
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD xBar μ : ℝ}
    (hτ : τC ≠ τD) (hC : 0 < payoffC U xBar) (hD : 0 < payoffD U xBar) :
    IsInteriorStationaryPair U τC τD xBar μ ∧ IsStationaryPopEigenvalue U τC τD xBar μ ↔
      μ = stationaryEigenvalue U τC τD xBar ∧ stationaryFun U τC τD xBar = 0 := by
  rw [isInteriorStationaryPair_iff_eq_stationaryEigenvalue hτ hC hD]
  constructor
  · rintro ⟨rfl, hpop⟩
    exact ⟨rfl, (isStationaryPopEigenvalue_stationaryEigenvalue_iff hτ hC hD).mp hpop⟩
  · rintro ⟨rfl, hF⟩
    exact ⟨rfl, (isStationaryPopEigenvalue_stationaryEigenvalue_iff hτ hC hD).mpr hF⟩

/-- If $\tau_C \neq \tau_D$, $U_C(\bar x) > 0$, $U_D(\bar x) > 0$, $p_0 \neq 0$, and $\bar x$ is a
root of `stationaryFun U τC τD xBar = 0`, then the constant frequency $x(t) = \bar x$ and
exponentially growing population $p(t) = p_0 e^{\bar\lambda t}$ with
$\bar\lambda = \mathrm{stationaryEigenvalue}(U, \tau_C, \tau_D, \bar x)$ form a solution of the
delayed replicator DDE system `IsDelayedReplicatorSol`. -/
theorem isDelayedReplicatorSol_stationary
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD xBar p₀ : ℝ}
    (hτ : τC ≠ τD) (hC : 0 < payoffC U xBar) (hD : 0 < payoffD U xBar)
    (hp₀ : p₀ ≠ 0) (hF : stationaryFun U τC τD xBar = 0) :
    IsDelayedReplicatorSol U τC τD
      (fun _ ↦ xBar) (fun t ↦ p₀ * Real.exp (stationaryEigenvalue U τC τD xBar * t))
      (fun _ ↦ xBar) (fun t ↦ p₀ * Real.exp (stationaryEigenvalue U τC τD xBar * t)) := by
  set μBar := stationaryEigenvalue U τC τD xBar
  have hpair : IsInteriorStationaryPair U τC τD xBar μBar :=
    (isInteriorStationaryPair_iff_eq_stationaryEigenvalue hτ hC hD).mpr rfl
  have hpop := (isStationaryPopEigenvalue_stationaryEigenvalue_iff hτ hC hD).mpr hF
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, continuousOn_const, by fun_prop, ?_, ?_⟩
  · intro t _
    rw [freqRHS_const_exp U τC τD xBar hp₀ μBar t,
      (isInteriorStationaryPair_iff U τC τD xBar μBar).mp hpair, sub_self, mul_zero]
    exact hasDerivWithinAt_const t (Set.Ici 0) xBar
  · intro t _
    exact ((hasDerivAt_exp_popRHS_iff (t := t) hp₀).mpr hpop).hasDerivWithinAt

end Papers.arxiv_2102_03823

end

end

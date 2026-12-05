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

public import PaperLib.Optimization.GameTheory.EvolutionaryStability
public import Papers.arxiv_2102_03823.Defs
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases

/-!
# Non-Delayed Evolutionary Games, ESS Characterization, and Replicator Dynamics

This module formalizes the non-delayed ($\tau_C = \tau_D$, and $\tau_C = \tau_D = 0$) game-theoretic
and dynamical-systems statements in Jacek Miȩkisz and Marek Bodnar,
*"Evolution of populations with strategy-dependent time delays"* (`arXiv:2102.03823v1`):

* **Section II.B (lines 247–253)**: For equal delays $\tau_C = \tau_D$ in a Snowdrift-type game
  ($d < b < a < c$, and more generally whenever $d < b$ and $a < c$), the mixed Nash equilibrium
  $x^* = (b - d) / (b - d + c - a)$ is the unique evolutionarily stable strategy (ESS) on the
  two-strategy simplex, is a symmetric Nash equilibrium and replicator rest point, and is globally
  asymptotically stable on $(0, 1)$ for the non-delayed replicator ODE, while $x = 0$ and $x = 1$
  are unstable stationary states.
* **Section III.A (line 286)**: For Stag-hunt-type games ($b < d$ and $c < a$, including $U_1(a,
  \beta)$ with $a > 0$ and $\beta \in (0, 1)$), the pure strategies $x = 0$ and $x = 1$ are strict
  ESSs and locally asymptotically stable under the non-delayed replicator ODE, while $x^*$ is a
  unique unstable interior equilibrium (symmetric Nash and replicator equilibrium, not ESS)
  separating the basins of attraction $(0, x^*)$ and $(x^*, 1)$.

## Main declarations

* `Papers.arxiv_2102_03823.strategyProfile`: embedding $x \mapsto (x, 1 - x)$ into `Fin 2 → ℝ`.
* `Papers.arxiv_2102_03823.isEvolutionarilyStableOn_snowdrift_iff_eq`,
  `Papers.arxiv_2102_03823.existsUnique_isEvolutionarilyStableOn_snowdrift`,
  `Papers.arxiv_2102_03823.isNashEquilibriumOn_snowdrift_mixedNashFreq`,
  `Papers.arxiv_2102_03823.isReplicatorEquilibrium_snowdrift_mixedNashFreq`: ESS, Nash, and
  replicator-equilibrium characterization via `PaperLib.Optimization.GameTheory`.
* `Papers.arxiv_2102_03823.isEvolutionarilyStableOn_stagHunt_single_zero`,
  `Papers.arxiv_2102_03823.isEvolutionarilyStableOn_stagHunt_single_one`,
  `Papers.arxiv_2102_03823.not_isEvolutionarilyStableOn_stagHunt_mixedNashFreq`: ESS analysis of
  Stag-hunt games.
* `Papers.arxiv_2102_03823.IsNonDelayedReplicatorSol`,
  `Papers.arxiv_2102_03823.IsDelayedReplicatorSol.isNonDelayedReplicatorSol_of_zero_delay`:
  non-delayed 1D replicator ODE and link to `IsDelayedReplicatorSol` at $\tau_C = \tau_D = 0$.
* `Papers.arxiv_2102_03823.existsUnique_isNonDelayedReplicatorSol_of_mixedNashFreq`,
  `Papers.arxiv_2102_03823.IsNonDelayedReplicatorSol.tendsto_mixedNashFreq_of_snowdrift`,
  `Papers.arxiv_2102_03823.not_lyapunovStable_zero_of_snowdrift`,
  `Papers.arxiv_2102_03823.not_lyapunovStable_one_of_snowdrift`: global existence, uniqueness,
  exponential asymptotic stability of $x^*$, and instability of $0$ and $1$ in Snowdrift games.
* `Papers.arxiv_2102_03823.IsNonDelayedReplicatorSol.stagHunt_tendsto_zero_of_lt`,
  `Papers.arxiv_2102_03823.IsNonDelayedReplicatorSol.stagHunt_tendsto_one_of_gt`,
  `Papers.arxiv_2102_03823.not_lyapunovStable_mixedNashFreq_of_stagHunt`: Stag-hunt basin
  stability and instability of $x^*$.

## Source correspondence

* Section II.B (lines 247–253): `strategyProfile`,
  `isEvolutionarilyStableOn_snowdrift_iff_eq`, `existsUnique_isEvolutionarilyStableOn_snowdrift`,
  `isNashEquilibriumOn_snowdrift_mixedNashFreq`, `IsNonDelayedReplicatorSol`,
  `IsNonDelayedReplicatorSol.tendsto_mixedNashFreq_of_snowdrift`,
  `not_lyapunovStable_zero_of_snowdrift`, `not_lyapunovStable_one_of_snowdrift`.
* Section III.A (line 286): `isEvolutionarilyStableOn_stagHunt_single_zero`,
  `isEvolutionarilyStableOn_stagHunt_single_one`,
  `not_isEvolutionarilyStableOn_stagHunt_mixedNashFreq`,
  `IsNonDelayedReplicatorSol.stagHunt_tendsto_zero_of_lt`,
  `IsNonDelayedReplicatorSol.stagHunt_tendsto_one_of_gt`,
  `not_lyapunovStable_mixedNashFreq_of_stagHunt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2102_03823

/-! ### 1. Simplex embedding and matrix replicator bridges -/

/-- Canonical mixed strategy vector $(x, 1 - x)$ on `Fin 2` corresponding to frequency $x$ of
strategy $C$ (index `0`) and $1 - x$ of strategy $D$ (index `1`). -/
def strategyProfile (x : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then x else 1 - x

/-- Definitional unfolding of `strategyProfile`. -/
theorem strategyProfile_def (x : ℝ) :
    strategyProfile x = fun i : Fin 2 ↦ if i = 0 then x else 1 - x := by rfl

@[simp, grind =]
theorem strategyProfile_zero (x : ℝ) : strategyProfile x 0 = x := by rfl

@[simp, grind =]
theorem strategyProfile_one (x : ℝ) : strategyProfile x 1 = 1 - x := by rfl

/-- The embedding `strategyProfile : ℝ → Fin 2 → ℝ` is injective. -/
theorem strategyProfile_injective : Function.Injective strategyProfile := fun _ _ h ↦ by
  simpa using congrFun h 0

/-- At $x = 0$, `strategyProfile 0` coincides with the pure-$D$ basis vector `Pi.single 1 1`. -/
theorem strategyProfile_zero_eq_single_one : strategyProfile 0 = Pi.single 1 1 := by
  ext i; fin_cases i <;> simp

/-- At $x = 1$, `strategyProfile 1` coincides with the pure-$C$ basis vector `Pi.single 0 1`. -/
theorem strategyProfile_one_eq_single_zero : strategyProfile 1 = Pi.single 0 1 := by
  ext i; fin_cases i <;> simp

/-- A mixed strategy vector `strategyProfile x` lies in `GameTheory.simplexSet (Fin 2)` if and
only if $x \in [0, 1]$. -/
theorem strategyProfile_mem_simplexSet_iff {x : ℝ} :
    strategyProfile x ∈ GameTheory.simplexSet (Fin 2) ↔ x ∈ Set.Icc 0 1 := by
  rw [GameTheory.mem_simplexSet_iff, Fin.forall_fin_two, Fin.sum_univ_two]
  simp only [strategyProfile_zero, strategyProfile_one, add_sub_cancel, and_true]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, sub_nonneg.mp h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, sub_nonneg.mpr h1⟩⟩

/-- Every element of `GameTheory.simplexSet (Fin 2)` is of the form `strategyProfile (z 0)` with
$z_0 \in [0, 1]$. -/
theorem eq_strategyProfile_of_mem_simplexSet {z : Fin 2 → ℝ}
    (hz : z ∈ GameTheory.simplexSet (Fin 2)) :
    z 0 ∈ Set.Icc 0 1 ∧ z = strategyProfile (z 0) := by
  rw [GameTheory.mem_simplexSet_iff, Fin.forall_fin_two, Fin.sum_univ_two] at hz
  rcases hz with ⟨⟨h0, h1⟩, hsum⟩
  refine ⟨⟨h0, by linarith⟩, ?_⟩
  ext i; fin_cases i
  · rfl
  · simp; linarith

/-- Expected payoff of mixed strategy `strategyProfile y` against population `strategyProfile x`. -/
theorem dotProduct_strategyProfile_mulVec (U : Matrix (Fin 2) (Fin 2) ℝ) (y x : ℝ) :
    dotProduct (strategyProfile y) (U.mulVec (strategyProfile x)) =
      y * payoffC U x + (1 - y) * payoffD U x := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, strategyProfile_zero, strategyProfile_one,
    payoffC_def, payoffD_def]

/-- Payoff advantage of mutant `strategyProfile y` over incumbent `strategyProfile x` against
`strategyProfile x`. -/
theorem dotProduct_strategyProfile_sub_self (U : Matrix (Fin 2) (Fin 2) ℝ) (y x : ℝ) :
    dotProduct (strategyProfile y) (U.mulVec (strategyProfile x)) -
        dotProduct (strategyProfile x) (U.mulVec (strategyProfile x)) =
      (y - x) * (payoffC U x - payoffD U x) := by
  rw [dotProduct_strategyProfile_mulVec, dotProduct_strategyProfile_mulVec]
  ring

/-- Coordinate `0` of `GameTheory.replicatorVecField U (strategyProfile x)` matches the 1D
replicator vector field $x(1 - x)(U_C(x) - U_D(x))$. -/
theorem replicatorVecField_strategyProfile_zero (U : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    GameTheory.replicatorVecField U (strategyProfile x) 0 =
      x * (1 - x) * (payoffC U x - payoffD U x) := by
  rw [GameTheory.replicatorVecField_apply, strategyProfile_zero, dotProduct_strategyProfile_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, strategyProfile_zero, strategyProfile_one,
    payoffC_def]
  ring

/-- Coordinate `1` of `GameTheory.replicatorVecField U (strategyProfile x)` is the negation of
coordinate `0`. -/
theorem replicatorVecField_strategyProfile_one (U : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    GameTheory.replicatorVecField U (strategyProfile x) 1 =
      -(x * (1 - x) * (payoffC U x - payoffD U x)) := by
  rw [GameTheory.replicatorVecField_apply, strategyProfile_one, dotProduct_strategyProfile_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, strategyProfile_zero, strategyProfile_one,
    payoffD_def]
  ring

/-- For zero delays $\tau_C = \tau_D = 0$ and $p(t) \neq 0$, `freqRHS U 0 0 x p t` coincides with
the non-delayed replicator vector field `GameTheory.replicatorVecField U (strategyProfile (x t)) 0`.
-/
theorem freqRHS_zero_zero_eq_replicatorVecField (U : Matrix (Fin 2) (Fin 2) ℝ)
    {x p : ℝ → ℝ} {t : ℝ} (hp : p t ≠ 0) :
    freqRHS U 0 0 x p t = GameTheory.replicatorVecField U (strategyProfile (x t)) 0 := by
  rw [freqRHS_def, birthC_def, birthD_def, replicatorVecField_strategyProfile_zero]
  simp only [sub_zero]
  field_simp [hp]

/-- Characterization of matrix replicator rest points along `strategyProfile`. -/
theorem isReplicatorEquilibrium_strategyProfile_iff (U : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    GameTheory.IsReplicatorEquilibrium U (strategyProfile x) ↔
      x = 0 ∨ x = 1 ∨ payoffC U x = payoffD U x := by
  rw [GameTheory.isReplicatorEquilibrium_iff_vecField_eq_zero, funext_iff, Fin.forall_fin_two,
    Pi.zero_apply, Pi.zero_apply, replicatorVecField_strategyProfile_zero,
    replicatorVecField_strategyProfile_one, neg_eq_zero, and_self, mul_eq_zero, mul_eq_zero,
    sub_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)), or_assoc]

/-- Payoff difference factorization $U_C(x) - U_D(x) = (b - d + c - a)(x^* - x)$. -/
theorem payoffC_sub_payoffD_eq_mixedNashFreq {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hdenom : U 0 1 - U 1 1 + U 1 0 - U 0 0 ≠ 0) (x : ℝ) :
    payoffC U x - payoffD U x =
      (U 0 1 - U 1 1 + U 1 0 - U 0 0) * (mixedNashFreq U - x) := by
  rw [payoffC_def, payoffD_def, mixedNashFreq_def]
  field_simp [hdenom]
  ring

/-- Payoff difference factorization $U_C(x) - U_D(x) = (a - c + d - b)(x - x^*)$ for Stag-hunt
sign convention. -/
theorem payoffC_sub_payoffD_eq_sub_mixedNashFreq {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hdenom : U 0 1 - U 1 1 + U 1 0 - U 0 0 ≠ 0) (x : ℝ) :
    payoffC U x - payoffD U x =
      (U 0 0 - U 1 0 + U 1 1 - U 0 1) * (x - mixedNashFreq U) := by
  rw [payoffC_sub_payoffD_eq_mixedNashFreq hdenom]; ring

/-! ### 2. ESS, Nash, and replicator equilibria for Snowdrift and Stag-hunt games -/

/-- In a Snowdrift-type game ($d < b$ and $a < c$, covering $d < b < a < c$), `strategyProfile x*`
is an evolutionarily stable strategy on `GameTheory.simplexSet (Fin 2)`. -/
theorem isEvolutionarilyStableOn_snowdrift_mixedNashFreq {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hdb : U 1 1 < U 0 1) (hac : U 0 0 < U 1 0) :
    GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
      (fun y z ↦ dotProduct y (U.mulVec z)) (strategyProfile (mixedNashFreq U)) := by
  have hx_mem : mixedNashFreq U ∈ Set.Ioo 0 1 := mixedNashFreq_mem_Ioo hdb hac
  have hS : strategyProfile (mixedNashFreq U) ∈ GameTheory.simplexSet (Fin 2) :=
    strategyProfile_mem_simplexSet_iff.mpr ⟨le_of_lt hx_mem.1, le_of_lt hx_mem.2⟩
  have hκ : 0 < U 0 1 - U 1 1 + U 1 0 - U 0 0 := by linarith
  have hind : payoffC U (mixedNashFreq U) = payoffD U (mixedNashFreq U) :=
    (payoffC_eq_payoffD_iff_eq_mixedNashFreq (ne_of_gt hκ) (mixedNashFreq U)).mpr rfl
  refine GameTheory.isEvolutionarilyStableOn_of_payoff_eq_of_lt_diag hS ?_ ?_
  · intro y hy
    rcases eq_strategyProfile_of_mem_simplexSet hy with ⟨_, hy_eq⟩
    have hdiff := dotProduct_strategyProfile_sub_self U (y 0) (mixedNashFreq U)
    rw [hind, sub_self, mul_zero, sub_eq_zero] at hdiff
    rw [hy_eq]
    exact hdiff
  · intro y hy hne
    rcases eq_strategyProfile_of_mem_simplexSet hy with ⟨_, hy_eq⟩
    have hne0 : y 0 ≠ mixedNashFreq U := fun h ↦ hne (by rw [hy_eq, h])
    rw [hy_eq, ← sub_pos, dotProduct_strategyProfile_sub_self,
      payoffC_sub_payoffD_eq_mixedNashFreq (ne_of_gt hκ)]
    have hsq : 0 < (mixedNashFreq U - y 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne0.symm)
    rw [show (mixedNashFreq U - y 0) * ((U 0 1 - U 1 1 + U 1 0 - U 0 0) *
        (mixedNashFreq U - y 0)) =
        (U 0 1 - U 1 1 + U 1 0 - U 0 0) * (mixedNashFreq U - y 0) ^ 2 by ring]
    exact mul_pos hκ hsq

/-- Exact characterization of the unique constrained ESS in a Snowdrift-type game ($d < b$, $a < c$)
as `strategyProfile (mixedNashFreq U)`. -/
theorem isEvolutionarilyStableOn_snowdrift_iff_eq {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hdb : U 1 1 < U 0 1) (hac : U 0 0 < U 1 0) (z : Fin 2 → ℝ) :
    GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
      (fun y w ↦ dotProduct y (U.mulVec w)) z ↔ z = strategyProfile (mixedNashFreq U) := by
  have hx_mem : mixedNashFreq U ∈ Set.Ioo 0 1 := mixedNashFreq_mem_Ioo hdb hac
  have hS : strategyProfile (mixedNashFreq U) ∈ GameTheory.simplexSet (Fin 2) :=
    strategyProfile_mem_simplexSet_iff.mpr ⟨le_of_lt hx_mem.1, le_of_lt hx_mem.2⟩
  have hκ : 0 < U 0 1 - U 1 1 + U 1 0 - U 0 0 := by linarith
  have hind : payoffC U (mixedNashFreq U) = payoffD U (mixedNashFreq U) :=
    (payoffC_eq_payoffD_iff_eq_mixedNashFreq (ne_of_gt hκ) (mixedNashFreq U)).mpr rfl
  refine GameTheory.isEvolutionarilyStableOn_iff_eq_of_indifferent hS ?_ ?_
  · intro y hy
    rcases eq_strategyProfile_of_mem_simplexSet hy with ⟨_, hy_eq⟩
    have hdiff := dotProduct_strategyProfile_sub_self U (y 0) (mixedNashFreq U)
    rw [hind, sub_self, mul_zero, sub_eq_zero] at hdiff
    rw [hy_eq]
    exact hdiff
  · intro y hy hne
    rcases eq_strategyProfile_of_mem_simplexSet hy with ⟨_, hy_eq⟩
    have hne0 : y 0 ≠ mixedNashFreq U := fun h ↦ hne (by rw [hy_eq, h])
    rw [hy_eq, ← sub_pos, dotProduct_strategyProfile_sub_self,
      payoffC_sub_payoffD_eq_mixedNashFreq (ne_of_gt hκ)]
    have hsq : 0 < (mixedNashFreq U - y 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne0.symm)
    rw [show (mixedNashFreq U - y 0) * ((U 0 1 - U 1 1 + U 1 0 - U 0 0) *
        (mixedNashFreq U - y 0)) =
        (U 0 1 - U 1 1 + U 1 0 - U 0 0) * (mixedNashFreq U - y 0) ^ 2 by ring]
    exact mul_pos hκ hsq

/-- Unique existence of the constrained ESS on `GameTheory.simplexSet (Fin 2)` in a Snowdrift-type
game ($d < b$, $a < c$). -/
theorem existsUnique_isEvolutionarilyStableOn_snowdrift {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hdb : U 1 1 < U 0 1) (hac : U 0 0 < U 1 0) :
    ∃! z, GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
      (fun y w ↦ dotProduct y (U.mulVec w)) z :=
  ⟨strategyProfile (mixedNashFreq U), isEvolutionarilyStableOn_snowdrift_mixedNashFreq hdb hac,
    fun z hz ↦ (isEvolutionarilyStableOn_snowdrift_iff_eq hdb hac z).mp hz⟩

/-- In a Snowdrift-type game ($d < b$, $a < c$), the constant profile at
`strategyProfile (mixedNashFreq U)` is a symmetric two-player Nash equilibrium on the simplex. -/
theorem isNashEquilibriumOn_snowdrift_mixedNashFreq {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hdb : U 1 1 < U 0 1) (hac : U 0 0 < U 1 0) :
    GameTheory.IsNashEquilibriumOn (fun _ ↦ GameTheory.simplexSet (Fin 2))
      (GameTheory.twoPlayerSymmGame (fun y w ↦ dotProduct y (U.mulVec w)))
      (fun _ ↦ strategyProfile (mixedNashFreq U)) :=
  (isEvolutionarilyStableOn_snowdrift_mixedNashFreq hdb hac).isNashEquilibriumOn_twoPlayerSymmGame

/-- In a Snowdrift-type game ($d < b$, $a < c$), `strategyProfile (mixedNashFreq U)` is a rest
point of the replicator vector field. -/
theorem isReplicatorEquilibrium_snowdrift_mixedNashFreq {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hdb : U 1 1 < U 0 1) (hac : U 0 0 < U 1 0) :
    GameTheory.IsReplicatorEquilibrium U (strategyProfile (mixedNashFreq U)) :=
  GameTheory.isReplicatorEquilibrium_of_isEvolutionarilyStableOn
    (isEvolutionarilyStableOn_snowdrift_mixedNashFreq hdb hac)

/-- The pure strategy $x = 1$ (`Pi.single 0 1`) is a replicator equilibrium for any $2 \times 2$
payoff matrix $U$. -/
theorem isReplicatorEquilibrium_single_zero (U : Matrix (Fin 2) (Fin 2) ℝ) :
    GameTheory.IsReplicatorEquilibrium U (Pi.single 0 1) :=
  GameTheory.isReplicatorEquilibrium_single U 0

/-- The pure strategy $x = 0$ (`Pi.single 1 1`) is a replicator equilibrium for any $2 \times 2$
payoff matrix $U$. -/
theorem isReplicatorEquilibrium_single_one (U : Matrix (Fin 2) (Fin 2) ℝ) :
    GameTheory.IsReplicatorEquilibrium U (Pi.single 1 1) :=
  GameTheory.isReplicatorEquilibrium_single U 1

/-- In a Snowdrift-type game, the pure-$C$ strategy `Pi.single 0 1` ($x = 1$) is not an ESS. -/
theorem not_isEvolutionarilyStableOn_snowdrift_single_zero {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hdb : U 1 1 < U 0 1) (hac : U 0 0 < U 1 0) :
    ¬ GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
      (fun y w ↦ dotProduct y (U.mulVec w)) (Pi.single 0 1) := by
  intro hess
  have heq := (isEvolutionarilyStableOn_snowdrift_iff_eq hdb hac _).mp hess
  have hx := (mixedNashFreq_mem_Ioo hdb hac).2
  have h0 : (1 : ℝ) = mixedNashFreq U := by
    simpa [strategyProfile_zero] using congrFun heq 0
  linarith

/-- In a Snowdrift-type game, the pure-$D$ strategy `Pi.single 1 1` ($x = 0$) is not an ESS. -/
theorem not_isEvolutionarilyStableOn_snowdrift_single_one {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hdb : U 1 1 < U 0 1) (hac : U 0 0 < U 1 0) :
    ¬ GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
      (fun y w ↦ dotProduct y (U.mulVec w)) (Pi.single 1 1) := by
  intro hess
  have heq := (isEvolutionarilyStableOn_snowdrift_iff_eq hdb hac _).mp hess
  have hx := (mixedNashFreq_mem_Ioo hdb hac).1
  have h0 : (0 : ℝ) = mixedNashFreq U := by
    simpa [strategyProfile_zero] using congrFun heq 0
  linarith

/-- In a Stag-hunt game ($b < d$ and $c < a$), pure strategy $C$ (`Pi.single 0 1`, $x = 1$) is a
strict symmetric Nash equilibrium and hence an ESS on `GameTheory.simplexSet (Fin 2)`. -/
theorem isEvolutionarilyStableOn_stagHunt_single_zero {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hca : U 1 0 < U 0 0) :
    GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
      (fun y w ↦ dotProduct y (U.mulVec w)) (Pi.single 0 1) := by
  rw [← strategyProfile_one_eq_single_zero]
  refine GameTheory.isEvolutionarilyStableOn_of_payoff_lt
    (strategyProfile_mem_simplexSet_iff.mpr ⟨zero_le_one, le_rfl⟩) ?_
  intro y hy hne
  rcases eq_strategyProfile_of_mem_simplexSet hy with ⟨⟨_, hy1⟩, hy_eq⟩
  have hne1 : y 0 ≠ 1 := fun h ↦ hne (by rw [hy_eq, h])
  have hlt1 : 0 < 1 - y 0 := sub_pos.mpr (lt_of_le_of_ne hy1 hne1)
  have hdiff := dotProduct_strategyProfile_sub_self U (y 0) 1
  simp only [payoffC_one, payoffD_one] at hdiff
  rw [hy_eq]
  linarith [mul_pos hlt1 (sub_pos.mpr hca)]

/-- In a Stag-hunt game ($b < d$ and $c < a$), pure strategy $D$ (`Pi.single 1 1`, $x = 0$) is a
strict symmetric Nash equilibrium and hence an ESS on `GameTheory.simplexSet (Fin 2)`. -/
theorem isEvolutionarilyStableOn_stagHunt_single_one {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hbd : U 0 1 < U 1 1) :
    GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
      (fun y w ↦ dotProduct y (U.mulVec w)) (Pi.single 1 1) := by
  rw [← strategyProfile_zero_eq_single_one]
  refine GameTheory.isEvolutionarilyStableOn_of_payoff_lt
    (strategyProfile_mem_simplexSet_iff.mpr ⟨le_rfl, zero_le_one⟩) ?_
  intro y hy hne
  rcases eq_strategyProfile_of_mem_simplexSet hy with ⟨⟨hy0, _⟩, hy_eq⟩
  have hne0 : y 0 ≠ 0 := fun h ↦ hne (by rw [hy_eq, h])
  have hpos0 : 0 < y 0 := lt_of_le_of_ne hy0 hne0.symm
  have hdiff := dotProduct_strategyProfile_sub_self U (y 0) 0
  simp only [payoffC_zero, payoffD_zero] at hdiff
  rw [hy_eq]
  linarith [mul_pos hpos0 (sub_pos.mpr hbd)]

/-- In a Stag-hunt game ($b < d$ and $c < a$), the mixed equilibrium `strategyProfile x*` is a
symmetric Nash equilibrium on `GameTheory.simplexSet (Fin 2)`. -/
theorem isNashEquilibriumOn_stagHunt_mixedNashFreq {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hbd : U 0 1 < U 1 1) (hca : U 1 0 < U 0 0) :
    GameTheory.IsNashEquilibriumOn (fun _ ↦ GameTheory.simplexSet (Fin 2))
      (GameTheory.twoPlayerSymmGame (fun y w ↦ dotProduct y (U.mulVec w)))
      (fun _ ↦ strategyProfile (mixedNashFreq U)) := by
  have hx_mem : mixedNashFreq U ∈ Set.Ioo 0 1 := mixedNashFreq_mem_Ioo_of_stagHunt hbd hca
  have hS : strategyProfile (mixedNashFreq U) ∈ GameTheory.simplexSet (Fin 2) :=
    strategyProfile_mem_simplexSet_iff.mpr ⟨le_of_lt hx_mem.1, le_of_lt hx_mem.2⟩
  have hdenom : U 0 1 - U 1 1 + U 1 0 - U 0 0 ≠ 0 := by linarith
  have hind : payoffC U (mixedNashFreq U) = payoffD U (mixedNashFreq U) :=
    (payoffC_eq_payoffD_iff_eq_mixedNashFreq hdenom (mixedNashFreq U)).mpr rfl
  rw [GameTheory.isNashEquilibriumOn_const_twoPlayerSymmGame_iff]
  refine ⟨hS, fun y hy ↦ ?_⟩
  rcases eq_strategyProfile_of_mem_simplexSet hy with ⟨_, hy_eq⟩
  have hdiff := dotProduct_strategyProfile_sub_self U (y 0) (mixedNashFreq U)
  rw [hind, sub_self, mul_zero, sub_eq_zero] at hdiff
  rw [hy_eq, hdiff]

/-- In a Stag-hunt game ($b < d$ and $c < a$), `strategyProfile (mixedNashFreq U)` is a rest
point of the replicator vector field. -/
theorem isReplicatorEquilibrium_stagHunt_mixedNashFreq {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hbd : U 0 1 < U 1 1) (hca : U 1 0 < U 0 0) :
    GameTheory.IsReplicatorEquilibrium U (strategyProfile (mixedNashFreq U)) := by
  rw [isReplicatorEquilibrium_strategyProfile_iff]
  right; right
  exact (payoffC_eq_payoffD_iff_eq_mixedNashFreq (by linarith) _).mpr rfl

/-- In a Stag-hunt game ($b < d$ and $c < a$), the interior equilibrium
`strategyProfile (mixedNashFreq U)` is not an ESS. -/
theorem not_isEvolutionarilyStableOn_stagHunt_mixedNashFreq {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hbd : U 0 1 < U 1 1) (hca : U 1 0 < U 0 0) :
    ¬ GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
      (fun y w ↦ dotProduct y (U.mulVec w)) (strategyProfile (mixedNashFreq U)) := by
  intro hess
  have hx_mem := mixedNashFreq_mem_Ioo_of_stagHunt hbd hca
  have h1S : strategyProfile 1 ∈ GameTheory.simplexSet (Fin 2) :=
    strategyProfile_mem_simplexSet_iff.mpr ⟨zero_le_one, le_rfl⟩
  have hne : strategyProfile 1 ≠ strategyProfile (mixedNashFreq U) := by
    intro heq
    have h0 := strategyProfile_injective heq
    linarith [hx_mem.2]
  have hpay : dotProduct (strategyProfile 1) (U.mulVec (strategyProfile (mixedNashFreq U))) =
      dotProduct (strategyProfile (mixedNashFreq U))
        (U.mulVec (strategyProfile (mixedNashFreq U))) := by
    have hdiff := dotProduct_strategyProfile_sub_self U 1 (mixedNashFreq U)
    have hind : payoffC U (mixedNashFreq U) = payoffD U (mixedNashFreq U) :=
      (payoffC_eq_payoffD_iff_eq_mixedNashFreq (by linarith) _).mpr rfl
    rw [hind, sub_self, mul_zero, sub_eq_zero] at hdiff
    exact hdiff
  have hag := hess.against h1S hne
  rcases hag with hlt | ⟨_, hlt2⟩
  · linarith
  · have hdiff2 : dotProduct (strategyProfile 1) (U.mulVec (strategyProfile 1)) -
        dotProduct (strategyProfile (mixedNashFreq U)) (U.mulVec (strategyProfile 1)) =
        (1 - mixedNashFreq U) * (U 0 0 - U 1 0) := by
      rw [dotProduct_strategyProfile_mulVec, dotProduct_strategyProfile_mulVec]
      simp only [payoffC_one, payoffD_one]; ring
    have hpos : 0 < (1 - mixedNashFreq U) * (U 0 0 - U 1 0) :=
      mul_pos (sub_pos.mpr hx_mem.2) (sub_pos.mpr hca)
    linarith

/-- Specialization of the Stag-hunt ESS results to `stagHuntMatrix a β` ($a > 0, \beta \in (0, 1)$):
`Pi.single 0 1` and `Pi.single 1 1` are ESSs while `strategyProfile β` is a non-ESS replicator
equilibrium. -/
theorem stagHuntMatrix_ess_trichotomy {a β : ℝ} (ha : 0 < a) (hβ : β ∈ Set.Ioo 0 1) :
    GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
        (fun y w ↦ dotProduct y ((stagHuntMatrix a β).mulVec w)) (Pi.single 0 1) ∧
      GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
        (fun y w ↦ dotProduct y ((stagHuntMatrix a β).mulVec w)) (Pi.single 1 1) ∧
      GameTheory.IsReplicatorEquilibrium (stagHuntMatrix a β) (strategyProfile β) ∧
      ¬ GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
        (fun y w ↦ dotProduct y ((stagHuntMatrix a β).mulVec w)) (strategyProfile β) := by
  have hbd : stagHuntMatrix a β 0 1 < stagHuntMatrix a β 1 1 := by
    simpa using mul_pos hβ.1 ha
  have hca : stagHuntMatrix a β 1 0 < stagHuntMatrix a β 0 0 := by
    simp only [stagHuntMatrix_one_zero, stagHuntMatrix_zero_zero]
    nlinarith [hβ.2]
  have hmix : mixedNashFreq (stagHuntMatrix a β) = β := mixedNashFreq_stagHuntMatrix ha.ne'
  refine ⟨isEvolutionarilyStableOn_stagHunt_single_zero hca,
    isEvolutionarilyStableOn_stagHunt_single_one hbd, ?_, ?_⟩
  · simpa [hmix] using isReplicatorEquilibrium_stagHunt_mixedNashFreq hbd hca
  · simpa [hmix] using not_isEvolutionarilyStableOn_stagHunt_mixedNashFreq hbd hca

/-! ### 3. Non-delayed 1D replicator ODE, forward invariance, existence, and uniqueness -/

/-- Solution predicate for the classical non-delayed 1D replicator differential equation
$\frac{dx}{dt} = x(t)(1 - x(t))(U_C(x(t)) - U_D(x(t)))$ on $[0, \infty)$ with initial condition
$x(0) = x_0$. -/
def IsNonDelayedReplicatorSol (U : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : ℝ) (x : ℝ → ℝ) : Prop :=
  x 0 = x₀ ∧ ContinuousOn x (Set.Ici 0) ∧
    ∀ t ≥ 0, HasDerivWithinAt x (x t * (1 - x t) * (payoffC U (x t) - payoffD U (x t)))
      (Set.Ici 0) t

/-- Definitional unfolding of `IsNonDelayedReplicatorSol`. -/
theorem isNonDelayedReplicatorSol_def (U : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : ℝ) (x : ℝ → ℝ) :
    IsNonDelayedReplicatorSol U x₀ x = (x 0 = x₀ ∧ ContinuousOn x (Set.Ici 0) ∧
      ∀ t ≥ 0, HasDerivWithinAt x (x t * (1 - x t) * (payoffC U (x t) - payoffD U (x t)))
        (Set.Ici 0) t) := by rfl

@[simp, grind =]
theorem isNonDelayedReplicatorSol_iff (U : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : ℝ) (x : ℝ → ℝ) :
    IsNonDelayedReplicatorSol U x₀ x ↔ x 0 = x₀ ∧ ContinuousOn x (Set.Ici 0) ∧
      ∀ t ≥ 0, HasDerivWithinAt x (x t * (1 - x t) * (payoffC U (x t) - payoffD U (x t)))
        (Set.Ici 0) t := by rfl

/-- Zero-delay bridge: any solution `(x, p)` of `IsDelayedReplicatorSol U 0 0` with nonvanishing
population $p(t) \neq 0$ for $t \ge 0$ satisfies `IsNonDelayedReplicatorSol U (x 0) x`. -/
theorem IsDelayedReplicatorSol.isNonDelayedReplicatorSol_of_zero_delay
    {U : Matrix (Fin 2) (Fin 2) ℝ} {φx φp x p : ℝ → ℝ}
    (hsol : IsDelayedReplicatorSol U 0 0 φx φp x p) (hp : ∀ t ≥ 0, p t ≠ 0) :
    IsNonDelayedReplicatorSol U (x 0) x := by
  have hM : maxDelay 0 0 = 0 := by rw [maxDelay_def, max_self]
  rw [isDelayedReplicatorSol_iff] at hsol
  refine ⟨rfl, ?_, fun t ht ↦ ?_⟩
  · have hc := hsol.2.2.1; rw [hM, neg_zero] at hc; exact hc
  · have hderiv := hsol.2.2.2.2.1 t ht
    rwa [freqRHS_zero_zero_eq_replicatorVecField U (hp t ht),
      replicatorVecField_strategyProfile_zero] at hderiv

/-- Constant rest-point trajectories for `IsNonDelayedReplicatorSol`. -/
theorem isNonDelayedReplicatorSol_const_zero (U : Matrix (Fin 2) (Fin 2) ℝ) :
    IsNonDelayedReplicatorSol U 0 (fun _ ↦ 0) :=
  ⟨rfl, continuousOn_const, fun t _ ↦ by
    simpa using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : ℝ)⟩

/-- Constant all-$C$ trajectory `fun _ ↦ 1` solves `IsNonDelayedReplicatorSol`. -/
theorem isNonDelayedReplicatorSol_const_one (U : Matrix (Fin 2) (Fin 2) ℝ) :
    IsNonDelayedReplicatorSol U 1 (fun _ ↦ 1) :=
  ⟨rfl, continuousOn_const, fun t _ ↦ by
    simpa using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (1 : ℝ)⟩

/-- Constant mixed-equilibrium trajectory `fun _ ↦ x*` solves `IsNonDelayedReplicatorSol`
whenever $U_C(x^*) = U_D(x^*)$. -/
theorem isNonDelayedReplicatorSol_const_of_payoff_eq {U : Matrix (Fin 2) (Fin 2) ℝ} {xStar : ℝ}
    (h : payoffC U xStar = payoffD U xStar) :
    IsNonDelayedReplicatorSol U xStar (fun _ ↦ xStar) :=
  ⟨rfl, continuousOn_const, fun t _ ↦ by
    simpa [h] using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) xStar⟩

private lemma hasDerivWithinAt_Ico_of_Ici {f f' : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (ha : 0 ≤ a)
    (hf : ∀ s ≥ 0, HasDerivWithinAt f (f' s) (Set.Ici 0) s) :
    HasDerivWithinAt f (f' t) (Set.Ioo a b) t :=
  (hf t (le_trans ha (le_of_lt ht.1))).mono fun _ hs ↦ le_trans ha (le_of_lt hs.1)

/-- Global uniqueness of solutions to `IsNonDelayedReplicatorSol` on $[0, \infty)$ for any $2 \times
2$ payoff matrix $U$ and any initial value $x_0 \in \mathbb{R}$. -/
theorem IsNonDelayedReplicatorSol.eqOn_Ici {U : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ}
    {x₁ x₂ : ℝ → ℝ} (h₁ : IsNonDelayedReplicatorSol U x₀ x₁)
    (h₂ : IsNonDelayedReplicatorSol U x₀ x₂) :
    Set.EqOn x₁ x₂ (Set.Ici 0) := by
  intro T hT
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · exact h₁.1.trans h₂.1.symm
  · set f : ℝ → ℝ := fun u ↦ u * (1 - u) * (payoffC U u - payoffD U u)
    have hK₁ : IsCompact (Set.Icc 0 T) := isCompact_Icc
    obtain ⟨R₁, hR₁⟩ := hK₁.bddAbove_image (h₁.2.1.mono Set.Icc_subset_Ici_self).abs
    obtain ⟨R₂, hR₂⟩ := hK₁.bddAbove_image (h₂.2.1.mono Set.Icc_subset_Ici_self).abs
    set R : ℝ := max (max R₁ R₂) 0
    have hbd₁ : ∀ s ∈ Set.Icc 0 T, |x₁ s| ≤ R := fun s hs ↦
      le_trans (hR₁ ⟨s, hs, rfl⟩) (le_trans (le_max_left R₁ R₂) (le_max_left _ 0))
    have hbd₂ : ∀ s ∈ Set.Icc 0 T, |x₂ s| ≤ R := fun s hs ↦
      le_trans (hR₂ ⟨s, hs, rfl⟩) (le_trans (le_max_right R₁ R₂) (le_max_left _ 0))
    set α : ℝ := U 0 0 - U 0 1 - (U 1 0 - U 1 1)
    set β : ℝ := U 0 1 - U 1 1
    set A : ℝ := -α
    set B : ℝ := α - β
    set C : ℝ := β
    have hf_poly : ∀ u : ℝ, f u = A * u ^ 3 + B * u ^ 2 + C * u := fun u ↦ by
      simp only [f, payoffC_def, payoffD_def, A, B, C, α, β]; ring
    set L : ℝ := |A| * (3 * R ^ 2) + |B| * (2 * R) + |C|
    have hLip : ∀ u v : ℝ, |u| ≤ R → |v| ≤ R → |f u - f v| ≤ L * |u - v| := by
      intro u v hu hv
      rw [hf_poly, hf_poly]
      have hfac : (A * u ^ 3 + B * u ^ 2 + C * u) - (A * v ^ 3 + B * v ^ 2 + C * v) =
          (u - v) * (A * (u ^ 2 + u * v + v ^ 2) + B * (u + v) + C) := by ring
      rw [hfac, abs_mul]
      have hR0 : 0 ≤ R := le_max_right _ 0
      have h3 : |u ^ 2 + u * v + v ^ 2| ≤ 3 * R ^ 2 := by
        calc |u ^ 2 + u * v + v ^ 2| ≤ |u ^ 2 + u * v| + |v ^ 2| := abs_add_le _ _
          _ ≤ |u ^ 2| + |u * v| + |v ^ 2| := by linarith [abs_add_le (u ^ 2) (u * v)]
          _ = |u| ^ 2 + |u| * |v| + |v| ^ 2 := by simp [abs_mul, sq_abs]
          _ ≤ R ^ 2 + R * R + R ^ 2 := by nlinarith [abs_nonneg u, abs_nonneg v]
          _ = 3 * R ^ 2 := by ring
      have h2 : |u + v| ≤ 2 * R := by
        calc |u + v| ≤ |u| + |v| := abs_add_le u v
          _ ≤ 2 * R := by linarith
      have hcoef : |A * (u ^ 2 + u * v + v ^ 2) + B * (u + v) + C| ≤ L := by
        calc |A * (u ^ 2 + u * v + v ^ 2) + B * (u + v) + C|
            ≤ |A * (u ^ 2 + u * v + v ^ 2) + B * (u + v)| + |C| := abs_add_le _ _
          _ ≤ |A * (u ^ 2 + u * v + v ^ 2)| + |B * (u + v)| + |C| := by
                linarith [abs_add_le (A * (u ^ 2 + u * v + v ^ 2)) (B * (u + v))]
          _ = |A| * |u ^ 2 + u * v + v ^ 2| + |B| * |u + v| + |C| := by simp [abs_mul]
          _ ≤ |A| * (3 * R ^ 2) + |B| * (2 * R) + |C| := by
                gcongr
      calc |u - v| * |A * (u ^ 2 + u * v + v ^ 2) + B * (u + v) + C|
          ≤ |u - v| * L := mul_le_mul_of_nonneg_left hcoef (abs_nonneg _)
        _ = L * |u - v| := mul_comm _ _
    set V : ℝ → ℝ := fun s ↦ Real.exp (-2 * L * s) * (x₁ s - x₂ s) ^ 2
    have hVcont : ContinuousOn V (Set.Icc 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (((h₁.2.1.mono Set.Icc_subset_Ici_self).sub
          (h₂.2.1.mono Set.Icc_subset_Ici_self)).pow 2)
    have hVanti : AntitoneOn V (Set.Icc 0 T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hVcont
        (f' := fun s ↦ Real.exp (-2 * L * s) * (-2 * L * (x₁ s - x₂ s) ^ 2 +
          2 * (x₁ s - x₂ s) * (f (x₁ s) - f (x₂ s)))) ?_ ?_
      · rw [interior_Icc]
        intro s hs
        have hds := (hasDerivWithinAt_Ico_of_Ici hs le_rfl h₁.2.2).sub
          (hasDerivWithinAt_Ico_of_Ici hs le_rfl h₂.2.2)
        have hdexp : HasDerivWithinAt (fun t ↦ Real.exp (-2 * L * t))
            (-2 * L * Real.exp (-2 * L * s)) (Set.Ioo 0 T) s := by
          have := ((hasDerivAt_id' s).const_mul (-2 * L)).exp
          exact this.hasDerivWithinAt.congr_deriv (by ring)
        have hdsq := hds.pow 2
        refine (hdexp.mul hdsq).congr_deriv ?_
        simp only [f, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat]
        ring
      · rw [interior_Icc]
        intro s hs
        have hsIcc : s ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self hs
        have hbd := hLip (x₁ s) (x₂ s) (hbd₁ s hsIcc) (hbd₂ s hsIcc)
        have hmul_le : 2 * (x₁ s - x₂ s) * (f (x₁ s) - f (x₂ s)) ≤ 2 * L * (x₁ s - x₂ s) ^ 2 := by
          calc 2 * (x₁ s - x₂ s) * (f (x₁ s) - f (x₂ s))
              ≤ |2 * (x₁ s - x₂ s) * (f (x₁ s) - f (x₂ s))| := le_abs_self _
            _ = 2 * |x₁ s - x₂ s| * |f (x₁ s) - f (x₂ s)| := by
                  simp [abs_mul, mul_assoc]
            _ ≤ 2 * |x₁ s - x₂ s| * (L * |x₁ s - x₂ s|) := by
                  gcongr
            _ = 2 * L * (x₁ s - x₂ s) ^ 2 := by rw [← sq_abs (x₁ s - x₂ s)]; ring
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hVle : V T ≤ V 0 := hVanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    have hV0 : V 0 = 0 := by simp [V, h₁.1, h₂.1]
    have hVge : 0 ≤ V T := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hVT0 : V T = 0 := le_antisymm (hV0 ▸ hVle) hVge
    have hsq0 : (x₁ T - x₂ T) ^ 2 = 0 :=
      (mul_eq_zero.mp hVT0).resolve_left (Real.exp_ne_zero _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- A solution starting at $x_0 = 0$ remains identically $0$ for all $t \ge 0$. -/
theorem IsNonDelayedReplicatorSol.eq_zero_of_zero {U : Matrix (Fin 2) (Fin 2) ℝ}
    {x : ℝ → ℝ} (h : IsNonDelayedReplicatorSol U 0 x) {t : ℝ} (ht : 0 ≤ t) : x t = 0 :=
  h.eqOn_Ici (isNonDelayedReplicatorSol_const_zero U) ht

/-- A solution starting at $x_0 = 1$ remains identically $1$ for all $t \ge 0$. -/
theorem IsNonDelayedReplicatorSol.eq_one_of_one {U : Matrix (Fin 2) (Fin 2) ℝ}
    {x : ℝ → ℝ} (h : IsNonDelayedReplicatorSol U 1 x) {t : ℝ} (ht : 0 ≤ t) : x t = 1 :=
  h.eqOn_Ici (isNonDelayedReplicatorSol_const_one U) ht

/-- A solution starting at a payoff-indifferent point $x^*$ remains identically $x^*$ for all
$t \ge 0$. -/
theorem IsNonDelayedReplicatorSol.eq_const_of_payoff_eq {U : Matrix (Fin 2) (Fin 2) ℝ}
    {xStar : ℝ} {x : ℝ → ℝ} (hpay : payoffC U xStar = payoffD U xStar)
    (h : IsNonDelayedReplicatorSol U xStar x) {t : ℝ} (ht : 0 ≤ t) : x t = xStar :=
  h.eqOn_Ici (isNonDelayedReplicatorSol_const_of_payoff_eq hpay) ht

/-- Forward invariance of $(0, 1)$ for ANY $2 \times 2$ payoff matrix $U$: if $x_0 \in (0, 1)$,
then $x(t) \in (0, 1)$ for all $t \ge 0$. -/
theorem IsNonDelayedReplicatorSol.mem_Ioo_of_mem_Ioo {U : Matrix (Fin 2) (Fin 2) ℝ}
    {x₀ : ℝ} {x : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo 0 1) (h : IsNonDelayedReplicatorSol U x₀ x)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ Set.Ioo 0 1 := by
  by_contra hnot
  set S : Set ℝ := {s ∈ Set.Icc 0 t | x s ≤ 0 ∨ 1 ≤ x s}
  have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, by
    rw [Set.mem_Ioo, not_and_or] at hnot; rcases hnot with h1 | h1 <;> [left; right] <;> linarith⟩
  have hS_closed : IsClosed S := by
    have hcont : ContinuousOn x (Set.Icc 0 t) := h.2.1.mono Set.Icc_subset_Ici_self
    have hcl : IsClosed ({s ∈ Set.Icc 0 t | x s ∈ Set.Iic 0 ∪ Set.Ici 1}) :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic.union isClosed_Ici)
    exact hcl
  have ht₁_mem : sInf S ∈ S := hS_closed.csInf_mem hS_ne ⟨0, fun _ hs ↦ hs.1.1⟩
  set t₁ := sInf S
  have ht₁_pos : 0 < t₁ := by
    rcases eq_or_lt_of_le ht₁_mem.1.1 with h0 | hpos
    · exfalso
      have hx0_mem : x 0 ≤ 0 ∨ 1 ≤ x 0 := by simpa [← h0] using ht₁_mem.2
      rw [h.1] at hx0_mem
      rcases hx0_mem with hle | hge <;> linarith [hx₀.1, hx₀.2]
    · exact hpos
  have hIco : ∀ s ∈ Set.Ico 0 t₁, x s ∈ Set.Ioo 0 1 := by
    intro s hs
    by_contra hsnot
    have hs_mem : s ∈ S := ⟨⟨hs.1, le_trans (le_of_lt hs.2) ht₁_mem.1.2⟩, by
      rw [Set.mem_Ioo, not_and_or] at hsnot
      rcases hsnot with h1 | h1 <;> [left; right] <;> linarith⟩
    have hle : t₁ ≤ s := csInf_le ⟨0, fun u hu ↦ hu.1.1⟩ hs_mem
    linarith [hs.2]
  have hIcc : ∀ s ∈ Set.Icc 0 t₁, x s ∈ Set.Icc 0 1 := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · have hcont : ContinuousWithinAt x (Set.Ico 0 t₁) t₁ :=
        (h.2.1 t₁ ht₁_mem.1.1).mono (fun u hu ↦ hu.1)
      have hmem : ∀ᶠ u in 𝓝[Set.Ico 0 t₁] t₁, x u ∈ Set.Icc 0 1 := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu' := hIco u hu
        exact ⟨le_of_lt hu'.1, le_of_lt hu'.2⟩
      have hne : (𝓝[Set.Ico 0 t₁] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ico ht₁_pos.ne]; exact ⟨ht₁_pos.le, le_rfl⟩)
      exact isClosed_Icc.mem_of_tendsto hcont hmem
    · have hs' := hIco s ⟨hs.1, hlt⟩
      exact ⟨le_of_lt hs'.1, le_of_lt hs'.2⟩
  set K : ℝ := |U 0 0 - U 1 0| + |U 0 1 - U 1 1|
  have hK_bd : ∀ u ∈ Set.Icc 0 1, |payoffC U u - payoffD U u| ≤ K := by
    intro u hu
    have hdiff : payoffC U u - payoffD U u =
        (U 0 0 - U 1 0) * u + (U 0 1 - U 1 1) * (1 - u) := by
      simp only [payoffC_def, payoffD_def]; ring
    rw [hdiff]
    calc |(U 0 0 - U 1 0) * u + (U 0 1 - U 1 1) * (1 - u)|
        ≤ |(U 0 0 - U 1 0) * u| + |(U 0 1 - U 1 1) * (1 - u)| := abs_add_le _ _
      _ = |U 0 0 - U 1 0| * |u| + |U 0 1 - U 1 1| * |1 - u| := by simp [abs_mul]
      _ ≤ |U 0 0 - U 1 0| * 1 + |U 0 1 - U 1 1| * 1 := by
            have hu1 : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
            have hu2 : |1 - u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
            gcongr
      _ = K := by ring
  rcases ht₁_mem.2 with hx_le0 | hx_ge1
  · set W : ℝ → ℝ := fun s ↦ Real.exp (K * s) * x s
    have hWcont : ContinuousOn W (Set.Icc 0 t₁) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (h.2.1.mono (fun s hs ↦ hs.1))
    have hWmono : MonotoneOn W (Set.Icc 0 t₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₁) hWcont
        (f' := fun s ↦ Real.exp (K * s) * x s *
          (K + (1 - x s) * (payoffC U (x s) - payoffD U (x s)))) ?_ ?_
      · rw [interior_Icc]
        intro s hs
        have hdexp : HasDerivWithinAt (fun r ↦ Real.exp (K * r))
            (K * Real.exp (K * s)) (Set.Ioo 0 t₁) s :=
          (((hasDerivAt_id' s).const_mul K).exp).hasDerivWithinAt.congr_deriv (by ring)
        have hdx := hasDerivWithinAt_Ico_of_Ici hs le_rfl h.2.2
        exact (hdexp.mul hdx).congr_deriv (by ring)
      · rw [interior_Icc]
        intro s hs
        have hs' := hIcc s (Set.Ioo_subset_Icc_self hs)
        have hbd := hK_bd (x s) hs'
        have hterm : -(K) ≤ (1 - x s) * (payoffC U (x s) - payoffD U (x s)) := by
          have ha : |(1 - x s) * (payoffC U (x s) - payoffD U (x s))| ≤ K := by
            rw [abs_mul]
            calc |1 - x s| * |payoffC U (x s) - payoffD U (x s)|
                ≤ 1 * K := mul_le_mul (abs_le.mpr ⟨by linarith [hs'.2], by linarith [hs'.1]⟩)
                  hbd (abs_nonneg _) zero_le_one
              _ = K := one_mul K
          linarith [(abs_le.mp ha).1]
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hs'.1) (by linarith)
    have hle := hWmono ⟨le_rfl, le_of_lt ht₁_pos⟩ ⟨le_of_lt ht₁_pos, le_rfl⟩ (le_of_lt ht₁_pos)
    have hW0 : W 0 = x₀ := by simp [W, h.1]
    have hWt₁ : W t₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hx_le0
    linarith [hx₀.1]
  · set W : ℝ → ℝ := fun s ↦ Real.exp (K * s) * (1 - x s)
    have hWcont : ContinuousOn W (Set.Icc 0 t₁) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (continuousOn_const.sub (h.2.1.mono (fun s hs ↦ hs.1)))
    have hWmono : MonotoneOn W (Set.Icc 0 t₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₁) hWcont
        (f' := fun s ↦ Real.exp (K * s) * (1 - x s) *
          (K - x s * (payoffC U (x s) - payoffD U (x s)))) ?_ ?_
      · rw [interior_Icc]
        intro s hs
        have hdexp : HasDerivWithinAt (fun r ↦ Real.exp (K * r))
            (K * Real.exp (K * s)) (Set.Ioo 0 t₁) s :=
          (((hasDerivAt_id' s).const_mul K).exp).hasDerivWithinAt.congr_deriv (by ring)
        have hdx := (hasDerivWithinAt_const s (Set.Ioo 0 t₁) (1 : ℝ)).sub
          (hasDerivWithinAt_Ico_of_Ici hs le_rfl h.2.2)
        refine (hdexp.mul hdx).congr_deriv ?_
        simp only [Pi.sub_apply]
        ring
      · rw [interior_Icc]
        intro s hs
        have hs' := hIcc s (Set.Ioo_subset_Icc_self hs)
        have hbd := hK_bd (x s) hs'
        have hterm : x s * (payoffC U (x s) - payoffD U (x s)) ≤ K := by
          have ha : |x s * (payoffC U (x s) - payoffD U (x s))| ≤ K := by
            rw [abs_mul]
            calc |x s| * |payoffC U (x s) - payoffD U (x s)|
                ≤ 1 * K := mul_le_mul (abs_le.mpr ⟨by linarith [hs'.1], hs'.2⟩)
                  hbd (abs_nonneg _) zero_le_one
              _ = K := one_mul K
          linarith [(abs_le.mp ha).2]
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hs'.2)) (by linarith)
    have hle := hWmono ⟨le_rfl, le_of_lt ht₁_pos⟩ ⟨le_of_lt ht₁_pos, le_rfl⟩ (le_of_lt ht₁_pos)
    have hW0 : W 0 = 1 - x₀ := by simp [W, h.1]
    have hWt₁ : W t₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    linarith [hx₀.2]

private noncomputable def repAntiderivLeft (xStar x : ℝ) : ℝ :=
  (1 / xStar) * Real.log x + (1 / (1 - xStar)) * Real.log (1 - x) -
    (1 / (xStar * (1 - xStar))) * Real.log (xStar - x)

private noncomputable def repAntiderivRight (xStar x : ℝ) : ℝ :=
  (1 / xStar) * Real.log x + (1 / (1 - xStar)) * Real.log (1 - x) -
    (1 / (xStar * (1 - xStar))) * Real.log (x - xStar)

private lemma tendsto_log_nhdsGT_zero : Tendsto Real.log (𝓝[>] 0) atBot := by
  rw [← tendsto_neg_atTop_iff]
  have h : (fun x : ℝ ↦ -Real.log x) = fun x : ℝ ↦ Real.log x⁻¹ :=
    funext fun x ↦ (Real.log_inv x).symm
  rw [h]; exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

private lemma hasDerivAt_repAntiderivLeft {xStar x : ℝ} (hxStar : xStar ∈ Set.Ioo 0 1)
    (hx : x ∈ Set.Ioo 0 xStar) :
    HasDerivAt (repAntiderivLeft xStar) (1 / (x * (1 - x) * (xStar - x))) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := by linarith [hx.2, hxStar.2]
  have hxs : xStar - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  have h1 : HasDerivAt (fun y ↦ (1 / xStar) * Real.log y) ((1 / xStar) * x⁻¹) x :=
    (Real.hasDerivAt_log hx0).const_mul (1 / xStar)
  have h2 : HasDerivAt (fun y ↦ (1 / (1 - xStar)) * Real.log (1 - y))
      ((1 / (1 - xStar)) * ((1 - x)⁻¹ * (-1))) x :=
    ((Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id' x).const_sub (1 : ℝ))).const_mul
      (1 / (1 - xStar))
  have h3 : HasDerivAt (fun y ↦ (1 / (xStar * (1 - xStar))) * Real.log (xStar - y))
      ((1 / (xStar * (1 - xStar))) * ((xStar - x)⁻¹ * (-1))) x :=
    ((Real.hasDerivAt_log hxs).comp x ((hasDerivAt_id' x).const_sub xStar)).const_mul
      (1 / (xStar * (1 - xStar)))
  refine ((h1.add h2).sub h3).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)
    |>.congr_deriv ?_
  field_simp [hx0, hx1, hxs, hxStar.1.ne', sub_ne_zero.mpr hxStar.2.ne']; ring

private lemma hasDerivAt_repAntiderivRight {xStar x : ℝ} (hxStar : xStar ∈ Set.Ioo 0 1)
    (hx : x ∈ Set.Ioo xStar 1) :
    HasDerivAt (repAntiderivRight xStar) (1 / (x * (1 - x) * (xStar - x))) x := by
  have hx0 : x ≠ 0 := by linarith [hxStar.1, hx.1]
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  have hxs : x - xStar ≠ 0 := sub_ne_zero.mpr hx.1.ne'
  have hsx : xStar - x ≠ 0 := sub_ne_zero.mpr hx.1.ne
  have h1 : HasDerivAt (fun y ↦ (1 / xStar) * Real.log y) ((1 / xStar) * x⁻¹) x :=
    (Real.hasDerivAt_log hx0).const_mul (1 / xStar)
  have h2 : HasDerivAt (fun y ↦ (1 / (1 - xStar)) * Real.log (1 - y))
      ((1 / (1 - xStar)) * ((1 - x)⁻¹ * (-1))) x :=
    ((Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id' x).const_sub (1 : ℝ))).const_mul
      (1 / (1 - xStar))
  have h3 : HasDerivAt (fun y ↦ (1 / (xStar * (1 - xStar))) * Real.log (y - xStar))
      ((1 / (xStar * (1 - xStar))) * ((x - xStar)⁻¹ * 1)) x :=
    ((Real.hasDerivAt_log hxs).comp x ((hasDerivAt_id' x).sub_const xStar)).const_mul
      (1 / (xStar * (1 - xStar)))
  refine ((h1.add h2).sub h3).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)
    |>.congr_deriv ?_
  field_simp [hx0, hx1, hxs, hsx, hxStar.1.ne', sub_ne_zero.mpr hxStar.2.ne']; ring

private lemma strictMonoOn_repAntiderivLeft {xStar : ℝ} (hxStar : xStar ∈ Set.Ioo 0 1) :
    StrictMonoOn (repAntiderivLeft xStar) (Set.Ioo 0 xStar) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 xStar)
    (fun _ hx ↦ (hasDerivAt_repAntiderivLeft hxStar hx).continuousAt.continuousWithinAt)
    (fun _ hx ↦ (hasDerivAt_repAntiderivLeft hxStar
      (by rw [interior_Ioo] at hx; exact hx)).hasDerivWithinAt)
    fun x hx ↦ by
      rw [interior_Ioo] at hx
      exact div_pos one_pos (mul_pos (mul_pos hx.1 (by linarith [hx.2, hxStar.2]))
        (sub_pos.mpr hx.2))

private lemma strictAntiOn_repAntiderivRight {xStar : ℝ} (hxStar : xStar ∈ Set.Ioo 0 1) :
    StrictAntiOn (repAntiderivRight xStar) (Set.Ioo xStar 1) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo xStar 1)
    (fun _ hx ↦ (hasDerivAt_repAntiderivRight hxStar hx).continuousAt.continuousWithinAt)
    (fun _ hx ↦ (hasDerivAt_repAntiderivRight hxStar
      (by rw [interior_Ioo] at hx; exact hx)).hasDerivWithinAt)
    fun x hx ↦ by
      rw [interior_Ioo] at hx
      exact div_neg_of_pos_of_neg one_pos (mul_neg_of_pos_of_neg
        (mul_pos (lt_trans hxStar.1 hx.1) (sub_pos.mpr hx.2)) (sub_neg.mpr hx.1))

private lemma exists_unique_repAntiderivLeft {xStar : ℝ} (hxStar : xStar ∈ Set.Ioo 0 1) (y : ℝ) :
    ∃! x ∈ Set.Ioo 0 xStar, repAntiderivLeft xStar x = y := by
  have h1 : Tendsto (repAntiderivLeft xStar) (𝓝[>] 0) atBot := by
    have ht1 := Tendsto.const_mul_atBot (one_div_pos.mpr hxStar.1) tendsto_log_nhdsGT_zero
    have hc2 : ContinuousAt (fun x : ℝ ↦ (1 / (1 - xStar)) * Real.log (1 - x) -
        (1 / (xStar * (1 - xStar))) * Real.log (xStar - x)) 0 :=
      (continuousAt_const.mul ((Real.continuousAt_log (by norm_num)).comp
        (continuous_const.sub continuous_id).continuousAt)).sub
        (continuousAt_const.mul ((Real.continuousAt_log (by linarith [hxStar.1])).comp
          (continuous_const.sub continuous_id).continuousAt))
    exact (ht1.atBot_add (hc2.tendsto.mono_left nhdsWithin_le_nhds)).congr fun x ↦ by
      simp [repAntiderivLeft]; ring
  have h2 : Tendsto (repAntiderivLeft xStar) (𝓝[<] xStar) atTop := by
    have hcont_sub : Tendsto (fun x : ℝ ↦ xStar - x) (𝓝[<] xStar) (𝓝 0) := by
      have h : Continuous fun x : ℝ ↦ xStar - x := continuous_const.sub continuous_id
      simpa using (h.tendsto xStar).mono_left nhdsWithin_le_nhds
    have hsub : Tendsto (fun x : ℝ ↦ xStar - x) (𝓝[<] xStar) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcont_sub, eventually_nhdsWithin_of_forall fun _ hx ↦
        sub_pos.mpr hx⟩
    have ht3 := Tendsto.const_mul_atBot_of_neg
      (neg_neg_of_pos (one_div_pos.mpr (mul_pos hxStar.1 (sub_pos.mpr hxStar.2))))
      (tendsto_log_nhdsGT_zero.comp hsub)
    have hc12 : ContinuousAt (fun x : ℝ ↦
        (1 / xStar) * Real.log x + (1 / (1 - xStar)) * Real.log (1 - x)) xStar :=
      (continuousAt_const.mul ((Real.continuousAt_log hxStar.1.ne').comp continuousAt_id)).add
        (continuousAt_const.mul ((Real.continuousAt_log (sub_ne_zero.mpr hxStar.2.ne')).comp
          (continuous_const.sub continuous_id).continuousAt))
    exact ((hc12.tendsto.mono_left nhdsWithin_le_nhds).add_atTop ht3).congr fun x ↦ by
      simp [repAntiderivLeft, sub_eq_add_neg]
  have hev_a : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo 0 xStar ∧ repAntiderivLeft xStar x < y := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hxStar.1),
      h1.eventually (eventually_lt_atBot y)] with x hx0 hxS hF
    exact ⟨⟨hx0, hxS⟩, hF⟩
  obtain ⟨a, ha_mem, ha_lt⟩ := hev_a.exists
  have hev_b : ∀ᶠ x in 𝓝[<] xStar, x ∈ Set.Ioo a xStar ∧ y < repAntiderivLeft xStar x := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha_mem.2), self_mem_nhdsWithin,
      h2.eventually (eventually_gt_atTop y)] with x hxa hxS hF
    exact ⟨⟨hxa, hxS⟩, hF⟩
  obtain ⟨b, hb_mem, hb_gt⟩ := hev_b.exists
  have hcont : ContinuousOn (repAntiderivLeft xStar) (Set.Icc a b) := fun z hz ↦
    (hasDerivAt_repAntiderivLeft hxStar
      ⟨ha_mem.1.trans_le hz.1, hz.2.trans_lt hb_mem.2⟩).continuousAt.continuousWithinAt
  obtain ⟨x, hxIoo, hFx⟩ := intermediate_value_Ioo hb_mem.1.le hcont ⟨ha_lt, hb_gt⟩
  exact ⟨x, ⟨⟨ha_mem.1.trans hxIoo.1, hxIoo.2.trans hb_mem.2⟩, hFx⟩, fun z ⟨hz_mem, hFz⟩ ↦
    (strictMonoOn_repAntiderivLeft hxStar).injOn hz_mem
      ⟨ha_mem.1.trans hxIoo.1, hxIoo.2.trans hb_mem.2⟩ (hFz.trans hFx.symm)⟩

private lemma exists_unique_repAntiderivRight {xStar : ℝ} (hxStar : xStar ∈ Set.Ioo 0 1) (y : ℝ) :
    ∃! x ∈ Set.Ioo xStar 1, repAntiderivRight xStar x = y := by
  have h1 : Tendsto (repAntiderivRight xStar) (𝓝[>] xStar) atTop := by
    have hcont_sub : Tendsto (fun x : ℝ ↦ x - xStar) (𝓝[>] xStar) (𝓝 0) := by
      have h : Continuous fun x : ℝ ↦ x - xStar := continuous_id.sub continuous_const
      simpa using (h.tendsto xStar).mono_left nhdsWithin_le_nhds
    have hsub : Tendsto (fun x : ℝ ↦ x - xStar) (𝓝[>] xStar) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcont_sub, eventually_nhdsWithin_of_forall fun _ hx ↦
        sub_pos.mpr hx⟩
    have ht3 := Tendsto.const_mul_atBot_of_neg
      (neg_neg_of_pos (one_div_pos.mpr (mul_pos hxStar.1 (sub_pos.mpr hxStar.2))))
      (tendsto_log_nhdsGT_zero.comp hsub)
    have hc12 : ContinuousAt (fun x : ℝ ↦
        (1 / xStar) * Real.log x + (1 / (1 - xStar)) * Real.log (1 - x)) xStar :=
      (continuousAt_const.mul ((Real.continuousAt_log hxStar.1.ne').comp continuousAt_id)).add
        (continuousAt_const.mul ((Real.continuousAt_log (sub_ne_zero.mpr hxStar.2.ne')).comp
          (continuous_const.sub continuous_id).continuousAt))
    exact ((hc12.tendsto.mono_left nhdsWithin_le_nhds).add_atTop ht3).congr fun x ↦ by
      simp [repAntiderivRight, sub_eq_add_neg]
  have h2 : Tendsto (repAntiderivRight xStar) (𝓝[<] 1) atBot := by
    have hcont_sub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have h : Continuous fun x : ℝ ↦ (1 : ℝ) - x := continuous_const.sub continuous_id
      simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
    have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcont_sub, eventually_nhdsWithin_of_forall fun _ hx ↦
        sub_pos.mpr hx⟩
    have ht2 := Tendsto.const_mul_atBot (one_div_pos.mpr (sub_pos.mpr hxStar.2))
      (tendsto_log_nhdsGT_zero.comp hsub)
    have hlog1 : ContinuousAt (fun x : ℝ ↦ Real.log x) 1 :=
      Real.continuousAt_log one_ne_zero
    have hlog2 : ContinuousAt (fun x : ℝ ↦ Real.log (x - xStar)) 1 :=
      (Real.continuousAt_log (sub_pos.mpr hxStar.2).ne').comp_of_eq
        ((continuous_id.sub continuous_const).continuousAt :
          ContinuousAt (fun x : ℝ ↦ x - xStar) 1) rfl
    have hc13 : ContinuousAt (fun x : ℝ ↦
        (1 / xStar) * Real.log x -
          (1 / (xStar * (1 - xStar))) * Real.log (x - xStar)) (1 : ℝ) :=
      ((continuous_const.continuousAt (x := (1 : ℝ))).mul hlog1).sub
        ((continuous_const.continuousAt (x := (1 : ℝ))).mul hlog2)
    exact (ht2.atBot_add (hc13.tendsto.mono_left nhdsWithin_le_nhds)).congr fun x ↦ by
      simp [repAntiderivRight]; ring
  have hev_a : ∀ᶠ x in 𝓝[>] xStar, x ∈ Set.Ioo xStar 1 ∧ y < repAntiderivRight xStar x := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hxStar.2),
      h1.eventually (eventually_gt_atTop y)] with x hxS hx1 hF
    exact ⟨⟨hxS, hx1⟩, hF⟩
  obtain ⟨a, ha_mem, ha_gt⟩ := hev_a.exists
  have hev_b : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Set.Ioo a 1 ∧ repAntiderivRight xStar x < y := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha_mem.2), self_mem_nhdsWithin,
      h2.eventually (eventually_lt_atBot y)] with x hxa hx1 hF
    exact ⟨⟨hxa, hx1⟩, hF⟩
  obtain ⟨b, hb_mem, hb_lt⟩ := hev_b.exists
  have hcont : ContinuousOn (repAntiderivRight xStar) (Set.Icc a b) := fun z hz ↦
    (hasDerivAt_repAntiderivRight hxStar
      ⟨ha_mem.1.trans_le hz.1, hz.2.trans_lt hb_mem.2⟩).continuousAt.continuousWithinAt
  obtain ⟨x, hxIoo, hFx⟩ := intermediate_value_Ioo' hb_mem.1.le hcont ⟨hb_lt, ha_gt⟩
  exact ⟨x, ⟨⟨ha_mem.1.trans hxIoo.1, hxIoo.2.trans hb_mem.2⟩, hFx⟩, fun z ⟨hz_mem, hFz⟩ ↦
    (strictAntiOn_repAntiderivRight hxStar).injOn hz_mem
      ⟨ha_mem.1.trans hxIoo.1, hxIoo.2.trans hb_mem.2⟩ (hFz.trans hFx.symm)⟩

private noncomputable def repInvLeft (xStar y : ℝ) : ℝ :=
  if h : xStar ∈ Set.Ioo 0 1 then (exists_unique_repAntiderivLeft h y).choose else 0

private noncomputable def repInvRight (xStar y : ℝ) : ℝ :=
  if h : xStar ∈ Set.Ioo 0 1 then (exists_unique_repAntiderivRight h y).choose else 0

private lemma repInvLeft_mem {xStar : ℝ} (hxStar : xStar ∈ Set.Ioo 0 1) (y : ℝ) :
    repInvLeft xStar y ∈ Set.Ioo 0 xStar := by
  rw [repInvLeft, dite_eq_left hxStar]
  exact (exists_unique_repAntiderivLeft hxStar y).choose_spec.1.1

private lemma repAntiderivLeft_repInvLeft {xStar : ℝ} (hxStar : xStar ∈ Set.Ioo 0 1) (y : ℝ) :
    repAntiderivLeft xStar (repInvLeft xStar y) = y := by
  rw [repInvLeft, dite_eq_left hxStar]
  exact (exists_unique_repAntiderivLeft hxStar y).choose_spec.1.2

private lemma repInvLeft_repAntiderivLeft {xStar : ℝ} (hxStar : xStar ∈ Set.Ioo 0 1)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 xStar) : repInvLeft xStar (repAntiderivLeft xStar x) = x :=
  (strictMonoOn_repAntiderivLeft hxStar).injOn (repInvLeft_mem hxStar _) hx
    (repAntiderivLeft_repInvLeft hxStar _)

private lemma repInvRight_mem {xStar : ℝ} (hxStar : xStar ∈ Set.Ioo 0 1) (y : ℝ) :
    repInvRight xStar y ∈ Set.Ioo xStar 1 := by
  rw [repInvRight, dite_eq_left hxStar]
  exact (exists_unique_repAntiderivRight hxStar y).choose_spec.1.1

private lemma repAntiderivRight_repInvRight {xStar : ℝ} (hxStar : xStar ∈ Set.Ioo 0 1) (y : ℝ) :
    repAntiderivRight xStar (repInvRight xStar y) = y := by
  rw [repInvRight, dite_eq_left hxStar]
  exact (exists_unique_repAntiderivRight hxStar y).choose_spec.1.2

private lemma repInvRight_repAntiderivRight {xStar : ℝ} (hxStar : xStar ∈ Set.Ioo 0 1)
    {x : ℝ} (hx : x ∈ Set.Ioo xStar 1) : repInvRight xStar (repAntiderivRight xStar x) = x :=
  (strictAntiOn_repAntiderivRight hxStar).injOn (repInvRight_mem hxStar _) hx
    (repAntiderivRight_repInvRight hxStar _)

private lemma inv_of_strictMonoOn_props {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : StrictMonoOn f (Set.Ioo a b)) (hg_mem : ∀ y, g y ∈ Set.Ioo a b)
    (hg_inv : ∀ y, f (g y) = y) :
    StrictMono g ∧ Continuous g ∧ Tendsto g atTop (𝓝 b) ∧ Tendsto g atBot (𝓝 a) := by
  have hmono : StrictMono g := fun y₁ y₂ hy ↦ by
    by_contra hle; push Not at hle
    have h := hf.monotoneOn (hg_mem y₂) (hg_mem y₁) hle
    rw [hg_inv, hg_inv] at h; linarith
  refine ⟨hmono, Metric.continuous_iff.mpr fun y₀ ε hε ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_,
    Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  · have hx₀ := hg_mem y₀
    set x₁ := max ((a + g y₀) / 2) (g y₀ - ε / 2)
    set x₂ := min ((g y₀ + b) / 2) (g y₀ + ε / 2)
    have hx₁ : x₁ ∈ Set.Ioo a b :=
      ⟨lt_of_lt_of_le (by linarith [hx₀.1]) (le_max_left _ _), max_lt (by linarith [hx₀.2])
        (by linarith [hx₀.2])⟩
    have hx₂ : x₂ ∈ Set.Ioo a b :=
      ⟨lt_min (by linarith [hx₀.1]) (by linarith [hx₀.1]),
        lt_of_le_of_lt (min_le_left _ _) (by linarith [hx₀.2])⟩
    have hf₁ : f x₁ < y₀ := by
      rw [← hg_inv y₀]; exact hf hx₁ hx₀ (max_lt (by linarith [hx₀.1]) (by linarith))
    have hf₂ : y₀ < f x₂ := by
      rw [← hg_inv y₀]; exact hf hx₀ hx₂ (lt_min (by linarith [hx₀.2]) (by linarith))
    refine ⟨min (y₀ - f x₁) (f x₂ - y₀), lt_min (sub_pos.mpr hf₁) (sub_pos.mpr hf₂), fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hgy₁ : x₁ < g y := (hf.lt_iff_lt hx₁ (hg_mem y)).mp (by
      rw [hg_inv]; linarith [(abs_lt.mp hy).1, min_le_left (y₀ - f x₁) (f x₂ - y₀)])
    have hgy₂ : g y < x₂ := (hf.lt_iff_lt (hg_mem y) hx₂).mp (by
      rw [hg_inv]; linarith [(abs_lt.mp hy).2, min_le_right (y₀ - f x₁) (f x₂ - y₀)])
    exact abs_lt.mpr ⟨by linarith [le_max_right ((a + g y₀) / 2) (g y₀ - ε / 2)],
      by linarith [min_le_right ((g y₀ + b) / 2) (g y₀ + ε / 2)]⟩
  · set u := max ((a + b) / 2) (b - ε / 2)
    have hu : u ∈ Set.Ioo a b :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
    refine ⟨f u + 1, fun y hy ↦ ?_⟩
    have hu_lt : u < g y := (hf.lt_iff_lt hu (hg_mem y)).mp (by rw [hg_inv]; linarith)
    have hgy := hg_mem y
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right ((a + b) / 2) (b - ε / 2)], by linarith [hgy.2]⟩
  · rw [eventually_atBot]
    set u := min ((a + b) / 2) (a + ε / 2)
    have hu : u ∈ Set.Ioo a b :=
      ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    refine ⟨f u - 1, fun y hy ↦ ?_⟩
    have hgy_lt : g y < u := (hf.lt_iff_lt (hg_mem y) hu).mp (by rw [hg_inv]; linarith)
    have hgy := hg_mem y
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hgy.1], by linarith [min_le_right ((a + b) / 2) (a + ε / 2)]⟩

private lemma inv_of_strictAntiOn_props {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : StrictAntiOn f (Set.Ioo a b)) (hg_mem : ∀ y, g y ∈ Set.Ioo a b)
    (hg_inv : ∀ y, f (g y) = y) :
    StrictAnti g ∧ Continuous g ∧ Tendsto g atBot (𝓝 b) ∧ Tendsto g atTop (𝓝 a) := by
  obtain ⟨hmono, hcont, htop, hbot⟩ := inv_of_strictMonoOn_props hab
    (f := fun x ↦ -f x) (g := fun z ↦ g (-z)) (fun _ hx _ hy hxy ↦ neg_lt_neg (hf hx hy hxy))
    (fun z ↦ hg_mem (-z)) (fun z ↦ by simp [hg_inv])
  exact ⟨fun y₁ y₂ hy ↦ by simpa using hmono (neg_lt_neg hy),
    by simpa [Function.comp_def] using hcont.comp continuous_neg,
    by simpa [Function.comp_def] using htop.comp tendsto_neg_atBot_atTop,
    by simpa [Function.comp_def] using hbot.comp tendsto_neg_atTop_atBot⟩

private lemma mixedNashFreq_denom_ne_zero {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hxStar : mixedNashFreq U ∈ Set.Ioo 0 1) :
    U 0 1 - U 1 1 + U 1 0 - U 0 0 ≠ 0 := by
  intro h0
  have hz : mixedNashFreq U = 0 := by rw [mixedNashFreq_def, h0, div_zero]
  linarith [hxStar.1]

private lemma isNonDelayedReplicatorSol_repInvLeft {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hxStar : mixedNashFreq U ∈ Set.Ioo 0 1) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo 0 (mixedNashFreq U)) :
    let xStar := mixedNashFreq U
    let κ := U 0 1 - U 1 1 + U 1 0 - U 0 0
    let x : ℝ → ℝ := fun t ↦ repInvLeft xStar (repAntiderivLeft xStar x₀ + κ * t)
    IsNonDelayedReplicatorSol U x₀ x := by
  intro xStar κ x
  have hdenom : κ ≠ 0 := mixedNashFreq_denom_ne_zero hxStar
  have hg_cont : Continuous (repInvLeft xStar) := (inv_of_strictMonoOn_props hxStar.1
    (strictMonoOn_repAntiderivLeft hxStar) (repInvLeft_mem hxStar)
    (repAntiderivLeft_repInvLeft hxStar)).2.1
  have hx_cont : Continuous x :=
    hg_cont.comp (continuous_const.add (continuous_const.mul continuous_id))
  refine ⟨by dsimp [x, xStar]; rw [mul_zero, add_zero, repInvLeft_repAntiderivLeft hxStar hx₀],
    hx_cont.continuousOn, fun t _ ↦ ?_⟩
  set h : ℝ → ℝ := fun s ↦ repAntiderivLeft xStar x₀ + κ * s
  have hx_mem := repInvLeft_mem hxStar (h t)
  have hf_ne : 1 / (x t * (1 - x t) * (xStar - x t)) ≠ 0 :=
    (div_pos one_pos (mul_pos (mul_pos hx_mem.1 (by linarith [hx_mem.2, hxStar.2]))
      (sub_pos.mpr hx_mem.2))).ne'
  have hh : HasDerivAt h κ t :=
    (((hasDerivAt_id' t).const_mul κ).const_add (repAntiderivLeft xStar x₀)).congr_deriv (mul_one κ)
  have hderiv := HasDerivAt.of_comp_left (hg_cont.continuousAt.comp hh.continuousAt)
    (hasDerivAt_repAntiderivLeft hxStar hx_mem) hh hf_ne
    (Eventually.of_forall fun s ↦ repAntiderivLeft_repInvLeft hxStar (h s))
  refine hderiv.hasDerivWithinAt.congr_deriv ?_
  rw [payoffC_sub_payoffD_eq_mixedNashFreq hdenom]
  change κ / (1 / (x t * (1 - x t) * (xStar - x t))) = x t * (1 - x t) * (κ * (xStar - x t))
  rw [div_div_eq_mul_div, div_one]; ring

private lemma isNonDelayedReplicatorSol_repInvRight {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hxStar : mixedNashFreq U ∈ Set.Ioo 0 1) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (mixedNashFreq U) 1) :
    let xStar := mixedNashFreq U
    let κ := U 0 1 - U 1 1 + U 1 0 - U 0 0
    let x : ℝ → ℝ := fun t ↦ repInvRight xStar (repAntiderivRight xStar x₀ + κ * t)
    IsNonDelayedReplicatorSol U x₀ x := by
  intro xStar κ x
  have hdenom : κ ≠ 0 := mixedNashFreq_denom_ne_zero hxStar
  have hg_cont : Continuous (repInvRight xStar) := (inv_of_strictAntiOn_props hxStar.2
    (strictAntiOn_repAntiderivRight hxStar) (repInvRight_mem hxStar)
    (repAntiderivRight_repInvRight hxStar)).2.1
  have hx_cont : Continuous x :=
    hg_cont.comp (continuous_const.add (continuous_const.mul continuous_id))
  refine ⟨by dsimp [x, xStar]; rw [mul_zero, add_zero, repInvRight_repAntiderivRight hxStar hx₀],
    hx_cont.continuousOn, fun t _ ↦ ?_⟩
  set h : ℝ → ℝ := fun s ↦ repAntiderivRight xStar x₀ + κ * s
  have hx_mem := repInvRight_mem hxStar (h t)
  have hf_ne : 1 / (x t * (1 - x t) * (xStar - x t)) ≠ 0 :=
    (div_neg_of_pos_of_neg one_pos (mul_neg_of_pos_of_neg
      (mul_pos (lt_trans hxStar.1 hx_mem.1) (sub_pos.mpr hx_mem.2))
      (sub_neg.mpr hx_mem.1))).ne
  have hh : HasDerivAt h κ t :=
    (((hasDerivAt_id' t).const_mul κ).const_add (repAntiderivRight xStar x₀)).congr_deriv
      (mul_one κ)
  have hderiv := HasDerivAt.of_comp_left (hg_cont.continuousAt.comp hh.continuousAt)
    (hasDerivAt_repAntiderivRight hxStar hx_mem) hh hf_ne
    (Eventually.of_forall fun s ↦ repAntiderivRight_repInvRight hxStar (h s))
  refine hderiv.hasDerivWithinAt.congr_deriv ?_
  rw [payoffC_sub_payoffD_eq_mixedNashFreq hdenom]
  change κ / (1 / (x t * (1 - x t) * (xStar - x t))) = x t * (1 - x t) * (κ * (xStar - x t))
  rw [div_div_eq_mul_div, div_one]; ring

/-- Global existence and uniqueness on $[0, \infty)$ for the non-delayed 1D replicator ODE
whenever the mixed Nash equilibrium $x^*$ lies in $(0, 1)$ and $x_0 \in [0, 1]$. -/
theorem existsUnique_on_Ici_isNonDelayedReplicatorSol_of_mixedNashFreq
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hxStar : mixedNashFreq U ∈ Set.Ioo 0 1)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc 0 1) :
    ∃ x : ℝ → ℝ, IsNonDelayedReplicatorSol U x₀ x ∧
      ∀ x' : ℝ → ℝ, IsNonDelayedReplicatorSol U x₀ x' → Set.EqOn x' x (Set.Ici 0) := by
  have hsol : ∃ x : ℝ → ℝ, IsNonDelayedReplicatorSol U x₀ x := by
    rcases eq_or_lt_of_le hx₀.1 with rfl | hx0_pos
    · exact ⟨fun _ ↦ 0, isNonDelayedReplicatorSol_const_zero U⟩
    · rcases eq_or_lt_of_le hx₀.2 with rfl | hx0_lt1
      · exact ⟨fun _ ↦ 1, isNonDelayedReplicatorSol_const_one U⟩
      · rcases lt_trichotomy x₀ (mixedNashFreq U) with hlt | rfl | hgt
        · exact ⟨_, isNonDelayedReplicatorSol_repInvLeft hxStar ⟨hx0_pos, hlt⟩⟩
        · have hdenom := mixedNashFreq_denom_ne_zero hxStar
          exact ⟨_, isNonDelayedReplicatorSol_const_of_payoff_eq
            ((payoffC_eq_payoffD_iff_eq_mixedNashFreq hdenom (mixedNashFreq U)).mpr rfl)⟩
        · exact ⟨_, isNonDelayedReplicatorSol_repInvRight hxStar ⟨hgt, hx0_lt1⟩⟩
  rcases hsol with ⟨x, hx⟩
  exact ⟨x, hx, fun x' hx' ↦ hx'.eqOn_Ici hx⟩

/-! ### 4. Equal-delay stationary solutions -/

/-- Equal-delay stationary solution bridge: if $\tau_C = \tau_D = \tau$,
$U_C(\bar x) = U_D(\bar x)$, $\mu$ satisfies `IsStationaryPopEigenvalue U τ τ xBar μ`, and
$p_0 \neq 0$, then $(\bar x, p_0 e^{\mu t})$ solves `IsDelayedReplicatorSol U τ τ`. -/
theorem isDelayedReplicatorSol_same_delay_of_payoff_eq
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τ xBar p₀ μ : ℝ}
    (hpay : payoffC U xBar = payoffD U xBar)
    (hpop : IsStationaryPopEigenvalue U τ τ xBar μ) (hp₀ : p₀ ≠ 0) :
    IsDelayedReplicatorSol U τ τ
      (fun _ ↦ xBar) (fun t ↦ p₀ * Real.exp (μ * t))
      (fun _ ↦ xBar) (fun t ↦ p₀ * Real.exp (μ * t)) := by
  rw [isDelayedReplicatorSol_iff]
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, continuousOn_const, by fun_prop, ?_, ?_⟩
  · intro t _
    rw [freqRHS_const_exp U τ τ xBar hp₀ μ t, hpay, sub_self, mul_zero]
    exact hasDerivWithinAt_const t (Set.Ici 0) xBar
  · intro t _
    exact ((hasDerivAt_exp_popRHS_iff (t := t) hp₀).mpr hpop).hasDerivWithinAt

/-- Existence of a real stationary population growth rate $\mu$ solving
`IsStationaryPopEigenvalue U τ τ xBar μ` whenever $\tau \ge 0$, $U_C(\bar x) = U_D(\bar x)$, and
$U_C(\bar x) \ge 0$. -/
theorem exists_isStationaryPopEigenvalue_same_delay
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τ xBar : ℝ} (hτ : 0 ≤ τ)
    (hpay : payoffC U xBar = payoffD U xBar) (hC : 0 ≤ payoffC U xBar) :
    ∃ μ : ℝ, IsStationaryPopEigenvalue U τ τ xBar μ := by
  set c := payoffC U xBar
  set f : ℝ → ℝ := fun μ ↦ μ + 1 - c * Real.exp (-μ * τ)
  have hf_neg : f (-2) ≤ -1 := by
    have hnonneg : 0 ≤ c * Real.exp (-(-2) * τ) := mul_nonneg hC (Real.exp_pos _).le
    dsimp [f]; linarith
  have hf_pos : 1 ≤ f c := by
    have hexp : Real.exp (-c * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hle : c * Real.exp (-c * τ) ≤ c := mul_le_of_le_one_right hC hexp
    dsimp [f]; linarith
  have hle : (-2 : ℝ) ≤ c := by linarith
  have hcont : Continuous f := by fun_prop
  obtain ⟨μ, _, hμ⟩ := intermediate_value_Icc hle hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f (-2)) (f c) from ⟨by linarith, by linarith⟩)
  refine ⟨μ, ?_⟩
  rw [isStationaryPopEigenvalue_iff, ← hpay]
  have heq : μ + 1 - c * Real.exp (-μ * τ) = 0 := hμ
  calc μ + 1 = c * Real.exp (-μ * τ) := by linarith
    _ = xBar * c * Real.exp (-μ * τ) + (1 - xBar) * c * Real.exp (-μ * τ) := by ring

/-! ### 5. Global asymptotic stability in Snowdrift games (Section II.B, lines 247–253) -/

/-- In a Snowdrift-type game ($d < b$ and $a < c$, covering $d < b < a < c$), any non-delayed
replicator solution starting at $x_0 \in (0, 1)$ satisfies $x(t) \in (0, 1)$ and contracts toward
$x^* = \mathrm{mixedNashFreq}(U)$: $|x(t) - x^*| \le |x_0 - x^*|$ for all $t \ge 0$. -/
theorem IsNonDelayedReplicatorSol.snowdrift_bounds_of_mem_Ioo
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hdb : U 1 1 < U 0 1) (hac : U 0 0 < U 1 0)
    {x₀ : ℝ} {x : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo 0 1) (hx : IsNonDelayedReplicatorSol U x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ Set.Ioo 0 1 ∧ |x t - mixedNashFreq U| ≤ |x₀ - mixedNashFreq U| := by
  have hxStar := mixedNashFreq_mem_Ioo hdb hac
  set xStar := mixedNashFreq U
  set κ := U 0 1 - U 1 1 + U 1 0 - U 0 0
  have hκ : 0 < κ := by dsimp [κ]; linarith
  rcases lt_trichotomy x₀ xStar with hlt | rfl | hgt
  · have hL := inv_of_strictMonoOn_props hxStar.1 (strictMonoOn_repAntiderivLeft hxStar)
      (repInvLeft_mem hxStar) (repAntiderivLeft_repInvLeft hxStar)
    have hsol := isNonDelayedReplicatorSol_repInvLeft hxStar ⟨hx₀.1, hlt⟩
    have heq := hx.eqOn_Ici hsol ht
    have hmem := repInvLeft_mem hxStar (repAntiderivLeft xStar x₀ + κ * t)
    have hle : x₀ ≤ x t := by
      rw [heq]
      have harg : repAntiderivLeft xStar x₀ ≤ repAntiderivLeft xStar x₀ + κ * t := by
        linarith [mul_nonneg hκ.le ht]
      simpa [repInvLeft_repAntiderivLeft hxStar ⟨hx₀.1, hlt⟩] using hL.1.monotone harg
    refine ⟨⟨hmem.1.trans_eq heq.symm, (heq.symm ▸ hmem.2).trans hxStar.2⟩, ?_⟩
    rw [abs_of_neg (sub_neg.mpr (heq.symm ▸ hmem.2)), abs_of_neg (sub_neg.mpr hlt)]
    linarith
  · have hpay : payoffC U xStar = payoffD U xStar :=
      (payoffC_eq_payoffD_iff_eq_mixedNashFreq hκ.ne' xStar).mpr rfl
    have heq := hx.eq_const_of_payoff_eq hpay ht
    rw [heq]; exact ⟨hxStar, le_rfl⟩
  · have hR := inv_of_strictAntiOn_props hxStar.2 (strictAntiOn_repAntiderivRight hxStar)
      (repInvRight_mem hxStar) (repAntiderivRight_repInvRight hxStar)
    have hsol := isNonDelayedReplicatorSol_repInvRight hxStar ⟨hgt, hx₀.2⟩
    have heq := hx.eqOn_Ici hsol ht
    have hmem := repInvRight_mem hxStar (repAntiderivRight xStar x₀ + κ * t)
    have hle : x t ≤ x₀ := by
      rw [heq]
      have harg : repAntiderivRight xStar x₀ ≤ repAntiderivRight xStar x₀ + κ * t := by
        linarith [mul_nonneg hκ.le ht]
      simpa [repInvRight_repAntiderivRight hxStar ⟨hgt, hx₀.2⟩] using hR.1.antitone harg
    refine ⟨⟨hxStar.1.trans (heq.symm ▸ hmem.1), heq.symm ▸ hmem.2⟩, ?_⟩
    rw [abs_of_pos (sub_pos.mpr (heq.symm ▸ hmem.1)), abs_of_pos (sub_pos.mpr hgt)]
    linarith

/-- Global asymptotic stability of $x^* = \mathrm{mixedNashFreq}(U)$ on $(0, 1)$ in Snowdrift
games ($d < b$ and $a < c$, Section II.B, line 252): every solution of `IsNonDelayedReplicatorSol`
with $x_0 \in (0, 1)$ satisfies $\lim_{t \to +\infty} x(t) = x^*$. -/
theorem IsNonDelayedReplicatorSol.tendsto_mixedNashFreq_of_snowdrift
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hdb : U 1 1 < U 0 1) (hac : U 0 0 < U 1 0)
    {x₀ : ℝ} {x : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo 0 1) (hx : IsNonDelayedReplicatorSol U x₀ x) :
    Tendsto x atTop (𝓝 (mixedNashFreq U)) := by
  have hxStar := mixedNashFreq_mem_Ioo hdb hac
  set xStar := mixedNashFreq U
  set κ := U 0 1 - U 1 1 + U 1 0 - U 0 0
  have hκ : 0 < κ := by dsimp [κ]; linarith
  rcases lt_trichotomy x₀ xStar with hlt | rfl | hgt
  · have hL := inv_of_strictMonoOn_props hxStar.1 (strictMonoOn_repAntiderivLeft hxStar)
      (repInvLeft_mem hxStar) (repAntiderivLeft_repInvLeft hxStar)
    have hsol := isNonDelayedReplicatorSol_repInvLeft hxStar ⟨hx₀.1, hlt⟩
    have hlim_arg : Tendsto (fun t ↦ repAntiderivLeft xStar x₀ + κ * t) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hκ)
    refine (hL.2.2.1.comp hlim_arg).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hx.eqOn_Ici hsol ht).symm
  · have hpay : payoffC U xStar = payoffD U xStar :=
      (payoffC_eq_payoffD_iff_eq_mixedNashFreq hκ.ne' xStar).mpr rfl
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hx.eq_const_of_payoff_eq hpay ht).symm
  · have hR := inv_of_strictAntiOn_props hxStar.2 (strictAntiOn_repAntiderivRight hxStar)
      (repInvRight_mem hxStar) (repAntiderivRight_repInvRight hxStar)
    have hsol := isNonDelayedReplicatorSol_repInvRight hxStar ⟨hgt, hx₀.2⟩
    have hlim_arg : Tendsto (fun t ↦ repAntiderivRight xStar x₀ + κ * t) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hκ)
    refine (hR.2.2.2.comp hlim_arg).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hx.eqOn_Ici hsol ht).symm

/-- Lyapunov stability of $x^* = \mathrm{mixedNashFreq}(U)$ under `IsNonDelayedReplicatorSol` in
Snowdrift-type games ($d < b$ and $a < c$, Section II.B, line 252). -/
theorem lyapunovStable_mixedNashFreq_of_snowdrift
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hdb : U 1 1 < U 0 1) (hac : U 0 0 < U 1 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ (x₀ : ℝ) (x : ℝ → ℝ),
      |x₀ - mixedNashFreq U| < δ → IsNonDelayedReplicatorSol U x₀ x →
      ∀ t ≥ 0, |x t - mixedNashFreq U| < ε := by
  have hxStar := mixedNashFreq_mem_Ioo hdb hac
  intro ε hε
  set δ := min ε (min (mixedNashFreq U) (1 - mixedNashFreq U))
  have hδ : 0 < δ := lt_min hε (lt_min hxStar.1 (sub_pos.mpr hxStar.2))
  refine ⟨δ, hδ, fun x₀ x hx₀ hsol t ht ↦ ?_⟩
  have hbd := abs_lt.mp hx₀
  have hx₀_Ioo : x₀ ∈ Set.Ioo 0 1 := by
    have h1 := min_le_right ε (min (mixedNashFreq U) (1 - mixedNashFreq U))
    have h2 := min_le_left (mixedNashFreq U) (1 - mixedNashFreq U)
    have h3 := min_le_right (mixedNashFreq U) (1 - mixedNashFreq U)
    exact ⟨by linarith, by linarith⟩
  have hcon := (hsol.snowdrift_bounds_of_mem_Ioo hdb hac hx₀_Ioo ht).2
  exact lt_of_le_of_lt hcon (lt_of_lt_of_le hx₀ (min_le_left _ _))

/-- Instability of the pure-$D$ stationary state $x = 0$ in Snowdrift-type games ($d < b$, $a < c$,
Section II.B, line 253). -/
theorem not_lyapunovStable_zero_of_snowdrift
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hdb : U 1 1 < U 0 1) (hac : U 0 0 < U 1 0) :
    ∃ ε > 0, ∀ δ > 0, ∃ (x₀ : ℝ) (x : ℝ → ℝ) (t : ℝ),
      0 ≤ x₀ ∧ x₀ < δ ∧ IsNonDelayedReplicatorSol U x₀ x ∧ 0 ≤ t ∧ ε ≤ |x t - 0| := by
  have hxStar := mixedNashFreq_mem_Ioo hdb hac
  refine ⟨mixedNashFreq U / 2, half_pos hxStar.1, fun δ hδ ↦ ?_⟩
  set x₀ := min (δ / 2) (mixedNashFreq U / 2)
  have hx₀_Ioo : x₀ ∈ Set.Ioo 0 1 :=
    ⟨lt_min (half_pos hδ) (half_pos hxStar.1),
      (min_le_right _ _).trans_lt ((half_lt_self hxStar.1).trans hxStar.2)⟩
  obtain ⟨x, hsol, _⟩ := existsUnique_on_Ici_isNonDelayedReplicatorSol_of_mixedNashFreq hxStar
    ⟨hx₀_Ioo.1.le, hx₀_Ioo.2.le⟩
  have htend := hsol.tendsto_mixedNashFreq_of_snowdrift hdb hac hx₀_Ioo
  obtain ⟨t, ht0, htx⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (htend.eventually (lt_mem_nhds (half_lt_self hxStar.1)))).exists
  refine ⟨x₀, x, t, hx₀_Ioo.1.le, (min_le_left _ _).trans_lt (half_lt_self hδ), hsol, ht0, ?_⟩
  rw [sub_zero, abs_of_pos (lt_trans (half_pos hxStar.1) htx)]
  exact htx.le

/-- Instability of the pure-$C$ stationary state $x = 1$ in Snowdrift-type games ($d < b$, $a < c$,
Section II.B, line 253). -/
theorem not_lyapunovStable_one_of_snowdrift
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hdb : U 1 1 < U 0 1) (hac : U 0 0 < U 1 0) :
    ∃ ε > 0, ∀ δ > 0, ∃ (x₀ : ℝ) (x : ℝ → ℝ) (t : ℝ),
      x₀ ≤ 1 ∧ 1 - x₀ < δ ∧ IsNonDelayedReplicatorSol U x₀ x ∧ 0 ≤ t ∧ ε ≤ |x t - 1| := by
  have hxStar := mixedNashFreq_mem_Ioo hdb hac
  have h1x : 0 < 1 - mixedNashFreq U := sub_pos.mpr hxStar.2
  refine ⟨(1 - mixedNashFreq U) / 2, half_pos h1x, fun δ hδ ↦ ?_⟩
  set x₀ := max (1 - δ / 2) ((1 + mixedNashFreq U) / 2)
  have hx₀_Ioo : x₀ ∈ Set.Ioo 0 1 :=
    ⟨(hxStar.1.trans (by linarith : mixedNashFreq U < (1 + mixedNashFreq U) / 2)).trans_le
        (le_max_right _ _), max_lt (by linarith) (by linarith [hxStar.2])⟩
  obtain ⟨x, hsol, _⟩ := existsUnique_on_Ici_isNonDelayedReplicatorSol_of_mixedNashFreq hxStar
    ⟨hx₀_Ioo.1.le, hx₀_Ioo.2.le⟩
  have htend := hsol.tendsto_mixedNashFreq_of_snowdrift hdb hac hx₀_Ioo
  have hmid : mixedNashFreq U < (1 + mixedNashFreq U) / 2 := by linarith
  obtain ⟨t, ht0, htx⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (htend.eventually (gt_mem_nhds hmid))).exists
  refine ⟨x₀, x, t, hx₀_Ioo.2.le, ?_, hsol, ht0, ?_⟩
  · linarith [le_max_left (1 - δ / 2) ((1 + mixedNashFreq U) / 2)]
  · have hx_lt1 : x t < 1 := (hsol.snowdrift_bounds_of_mem_Ioo hdb hac hx₀_Ioo ht0).1.2
    rw [abs_of_neg (sub_neg.mpr hx_lt1)]
    linarith

/-! ### 6. Basins of attraction and instability of $x^*$ in Stag-hunt games (Section III.A) -/

/-- In a Stag-hunt game ($b < d$ and $c < a$), any non-delayed replicator solution with
$x_0 \in [0, x^*)$ stays in $[0, x_0]$ and converges to $0$ as $t \to +\infty$. -/
theorem IsNonDelayedReplicatorSol.stagHunt_tendsto_zero_of_lt
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hbd : U 0 1 < U 1 1) (hca : U 1 0 < U 0 0)
    {x₀ : ℝ} {x : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ico 0 (mixedNashFreq U))
    (hx : IsNonDelayedReplicatorSol U x₀ x) :
    (∀ t ≥ 0, 0 ≤ x t ∧ x t ≤ x₀) ∧ Tendsto x atTop (𝓝 0) := by
  have hxStar := mixedNashFreq_mem_Ioo_of_stagHunt hbd hca
  set xStar := mixedNashFreq U
  set κ := U 0 1 - U 1 1 + U 1 0 - U 0 0
  have hκ : κ < 0 := by dsimp [κ]; linarith
  rcases eq_or_lt_of_le hx₀.1 with rfl | hx₀_pos
  · refine ⟨fun t ht ↦ ?_, tendsto_const_nhds.congr' ?_⟩
    · rw [hx.eq_zero_of_zero ht]; exact ⟨le_rfl, le_rfl⟩
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hx.eq_zero_of_zero ht).symm
  · have hL := inv_of_strictMonoOn_props hxStar.1 (strictMonoOn_repAntiderivLeft hxStar)
      (repInvLeft_mem hxStar) (repAntiderivLeft_repInvLeft hxStar)
    have hsol := isNonDelayedReplicatorSol_repInvLeft hxStar ⟨hx₀_pos, hx₀.2⟩
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · have heq := hx.eqOn_Ici hsol ht
      have hmem := repInvLeft_mem hxStar (repAntiderivLeft xStar x₀ + κ * t)
      have harg : repAntiderivLeft xStar x₀ + κ * t ≤ repAntiderivLeft xStar x₀ := by
        linarith [mul_nonpos_of_nonpos_of_nonneg hκ.le ht]
      have hle : x t ≤ x₀ := by
        rw [heq]
        simpa [repInvLeft_repAntiderivLeft hxStar ⟨hx₀_pos, hx₀.2⟩] using hL.1.monotone harg
      exact ⟨(heq.symm ▸ hmem.1).le, hle⟩
    · have hlim_arg : Tendsto (fun t ↦ repAntiderivLeft xStar x₀ + κ * t) atTop atBot :=
        tendsto_const_nhds.add_atBot (tendsto_id.const_mul_atTop_of_neg hκ)
      refine (hL.2.2.2.comp hlim_arg).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hx.eqOn_Ici hsol ht).symm

/-- In a Stag-hunt game ($b < d$ and $c < a$), any non-delayed replicator solution with
$x_0 \in (x^*, 1]$ stays in $[x_0, 1]$ and converges to $1$ as $t \to +\infty$. -/
theorem IsNonDelayedReplicatorSol.stagHunt_tendsto_one_of_gt
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hbd : U 0 1 < U 1 1) (hca : U 1 0 < U 0 0)
    {x₀ : ℝ} {x : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioc (mixedNashFreq U) 1)
    (hx : IsNonDelayedReplicatorSol U x₀ x) :
    (∀ t ≥ 0, x₀ ≤ x t ∧ x t ≤ 1) ∧ Tendsto x atTop (𝓝 1) := by
  have hxStar := mixedNashFreq_mem_Ioo_of_stagHunt hbd hca
  set xStar := mixedNashFreq U
  set κ := U 0 1 - U 1 1 + U 1 0 - U 0 0
  have hκ : κ < 0 := by dsimp [κ]; linarith
  rcases eq_or_lt_of_le hx₀.2 with rfl | hx₀_lt
  · refine ⟨fun t ht ↦ ?_, tendsto_const_nhds.congr' ?_⟩
    · rw [hx.eq_one_of_one ht]; exact ⟨le_rfl, le_rfl⟩
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hx.eq_one_of_one ht).symm
  · have hR := inv_of_strictAntiOn_props hxStar.2 (strictAntiOn_repAntiderivRight hxStar)
      (repInvRight_mem hxStar) (repAntiderivRight_repInvRight hxStar)
    have hsol := isNonDelayedReplicatorSol_repInvRight hxStar ⟨hx₀.1, hx₀_lt⟩
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · have heq := hx.eqOn_Ici hsol ht
      have hmem := repInvRight_mem hxStar (repAntiderivRight xStar x₀ + κ * t)
      have harg : repAntiderivRight xStar x₀ + κ * t ≤ repAntiderivRight xStar x₀ := by
        linarith [mul_nonpos_of_nonpos_of_nonneg hκ.le ht]
      have hle : x₀ ≤ x t := by
        rw [heq]
        simpa [repInvRight_repAntiderivRight hxStar ⟨hx₀.1, hx₀_lt⟩] using hR.1.antitone harg
      exact ⟨hle, (heq.symm ▸ hmem.2).le⟩
    · have hlim_arg : Tendsto (fun t ↦ repAntiderivRight xStar x₀ + κ * t) atTop atBot :=
        tendsto_const_nhds.add_atBot (tendsto_id.const_mul_atTop_of_neg hκ)
      refine (hR.2.2.1.comp hlim_arg).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hx.eqOn_Ici hsol ht).symm

/-- Lyapunov stability of $x = 0$ in Stag-hunt games ($b < d$ and $c < a$). -/
theorem lyapunovStable_zero_of_stagHunt
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hbd : U 0 1 < U 1 1) (hca : U 1 0 < U 0 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ (x₀ : ℝ) (x : ℝ → ℝ),
      0 ≤ x₀ → x₀ < δ → IsNonDelayedReplicatorSol U x₀ x → ∀ t ≥ 0, |x t - 0| < ε := by
  have hxStar := mixedNashFreq_mem_Ioo_of_stagHunt hbd hca
  intro ε hε
  refine ⟨min ε (mixedNashFreq U), lt_min hε hxStar.1, fun x₀ x hx0 hlt hsol t ht ↦ ?_⟩
  have hbd_sol := (hsol.stagHunt_tendsto_zero_of_lt hbd hca
    ⟨hx0, hlt.trans_le (min_le_right _ _)⟩).1 t ht
  rw [sub_zero, abs_of_nonneg hbd_sol.1]
  exact hbd_sol.2.trans_lt (hlt.trans_le (min_le_left _ _))

/-- Lyapunov stability of $x = 1$ in Stag-hunt games ($b < d$ and $c < a$). -/
theorem lyapunovStable_one_of_stagHunt
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hbd : U 0 1 < U 1 1) (hca : U 1 0 < U 0 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ (x₀ : ℝ) (x : ℝ → ℝ),
      x₀ ≤ 1 → |x₀ - 1| < δ → IsNonDelayedReplicatorSol U x₀ x → ∀ t ≥ 0, |x t - 1| < ε := by
  have hxStar := mixedNashFreq_mem_Ioo_of_stagHunt hbd hca
  intro ε hε
  refine ⟨min ε (1 - mixedNashFreq U), lt_min hε (sub_pos.mpr hxStar.2),
    fun x₀ x hx1 hlt hsol t ht ↦ ?_⟩
  have hx₀_gt : mixedNashFreq U < x₀ := by
    have := (abs_lt.mp hlt).1
    linarith [min_le_right ε (1 - mixedNashFreq U)]
  have hbd_sol := (hsol.stagHunt_tendsto_one_of_gt hbd hca ⟨hx₀_gt, hx1⟩).1 t ht
  rw [abs_of_nonpos (sub_nonpos.mpr hbd_sol.2)]
  have := (abs_lt.mp hlt).1
  linarith [min_le_left ε (1 - mixedNashFreq U), hbd_sol.1]

/-- Instability of the interior mixed Nash equilibrium $x^* = \mathrm{mixedNashFreq}(U)$ in
Stag-hunt games ($b < d$ and $c < a$, Section III.A, line 286). -/
theorem not_lyapunovStable_mixedNashFreq_of_stagHunt
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hbd : U 0 1 < U 1 1) (hca : U 1 0 < U 0 0) :
    ∃ ε > 0, ∀ δ > 0, ∃ (x₀ : ℝ) (x : ℝ → ℝ) (t : ℝ),
      x₀ ∈ Set.Ioo 0 1 ∧ |x₀ - mixedNashFreq U| < δ ∧
      IsNonDelayedReplicatorSol U x₀ x ∧ 0 ≤ t ∧ ε ≤ |x t - mixedNashFreq U| := by
  have hxStar := mixedNashFreq_mem_Ioo_of_stagHunt hbd hca
  have h1x : 0 < 1 - mixedNashFreq U := sub_pos.mpr hxStar.2
  refine ⟨(1 - mixedNashFreq U) / 2, half_pos h1x, fun δ hδ ↦ ?_⟩
  set x₀ := min (mixedNashFreq U + δ / 2) ((1 + mixedNashFreq U) / 2)
  have hx₀_gt : mixedNashFreq U < x₀ :=
    lt_min (by linarith) (by linarith [hxStar.2])
  have hx₀_lt1 : x₀ < 1 := (min_le_right _ _).trans_lt (by linarith [hxStar.2])
  have hx₀_Ioo : x₀ ∈ Set.Ioo 0 1 := ⟨hxStar.1.trans hx₀_gt, hx₀_lt1⟩
  obtain ⟨x, hsol, _⟩ := existsUnique_on_Ici_isNonDelayedReplicatorSol_of_mixedNashFreq hxStar
    ⟨hx₀_Ioo.1.le, hx₀_Ioo.2.le⟩
  have htend := (hsol.stagHunt_tendsto_one_of_gt hbd hca ⟨hx₀_gt, hx₀_lt1.le⟩).2
  obtain ⟨t, ht0, htx⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (htend.eventually (lt_mem_nhds (by linarith : (1 + mixedNashFreq U) / 2 < 1)))).exists
  refine ⟨x₀, x, t, hx₀_Ioo, ?_, hsol, ht0, ?_⟩
  · rw [abs_of_pos (sub_pos.mpr hx₀_gt)]
    linarith [min_le_left (mixedNashFreq U + δ / 2) ((1 + mixedNashFreq U) / 2)]
  · rw [abs_of_pos (by linarith)]
    linarith

/-- Non-delayed basins of attraction and instability of $\beta$ specialized to `stagHuntMatrix a β`
for $a > 0$ and $\beta \in (0, 1)$ (Section III.A, line 286). -/
theorem stagHuntMatrix_nonDelayed_dynamics {a β : ℝ} (ha : 0 < a) (hβ : β ∈ Set.Ioo 0 1) :
    (∀ x₀ x, x₀ ∈ Set.Ico 0 β → IsNonDelayedReplicatorSol (stagHuntMatrix a β) x₀ x →
      Tendsto x atTop (𝓝 0)) ∧
    (∀ x₀ x, x₀ ∈ Set.Ioc β 1 → IsNonDelayedReplicatorSol (stagHuntMatrix a β) x₀ x →
      Tendsto x atTop (𝓝 1)) ∧
    (∃ ε > 0, ∀ δ > 0, ∃ (x₀ : ℝ) (x : ℝ → ℝ) (t : ℝ),
      x₀ ∈ Set.Ioo 0 1 ∧ |x₀ - β| < δ ∧
      IsNonDelayedReplicatorSol (stagHuntMatrix a β) x₀ x ∧ 0 ≤ t ∧ ε ≤ |x t - β|) := by
  have hbd : stagHuntMatrix a β 0 1 < stagHuntMatrix a β 1 1 := by
    simpa using mul_pos hβ.1 ha
  have hca : stagHuntMatrix a β 1 0 < stagHuntMatrix a β 0 0 := by
    simp only [stagHuntMatrix_one_zero, stagHuntMatrix_zero_zero]
    nlinarith [hβ.2]
  have hmix : mixedNashFreq (stagHuntMatrix a β) = β := mixedNashFreq_stagHuntMatrix ha.ne'
  refine ⟨fun x₀ x hx₀ hsol ↦ (hsol.stagHunt_tendsto_zero_of_lt hbd hca (hmix.symm ▸ hx₀)).2,
    fun x₀ x hx₀ hsol ↦ (hsol.stagHunt_tendsto_one_of_gt hbd hca (hmix.symm ▸ hx₀)).2, ?_⟩
  simpa [hmix] using not_lyapunovStable_mixedNashFreq_of_stagHunt hbd hca

end Papers.arxiv_2102_03823

end

end


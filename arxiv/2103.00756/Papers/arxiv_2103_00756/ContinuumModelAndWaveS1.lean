module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizhum Rahman, Robert Marangell, Dietmar
   Oelz, "Classification and stability analysis of polarising and depolarising travelling wave
   solutions for a model of collective cell migration", arXiv:2103.00756v1,
   https://arxiv.org/abs/2103.00756, DOI: https://doi.org/10.1016/j.amc.2022.126954. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Continuum Cell Migration Model and Travelling Wave Solution S1

This module formalizes under standard Lean axioms the governing 1D discrete and continuum models
of collective epithelial cell migration, the travelling wave ODE reduction, the auxiliary functions
$g$ and $h$ together with their inverses, the explicit polarisation wave solution S1 triggered by a
departing cell sheet, and its exact asymptotic exponential decay rate as $z \to -\infty$ from
Nizhum Rahman, Robert Marangell, and Dietmar Oelz, *Classification and stability analysis of
polarising and depolarising travelling wave solutions for a model of collective cell migration*
(`arXiv:2103.00756v1`).

## Main declarations

- **Active motility and single-cell polarity ODE**: `activeMotility`,
  `singleCellField`, `singleCellField_eq_zero_iff`,
  `hasDerivAt_singleCell_lower`,
  `tendsto_singleCell_lower_atTop`,
  `hasDerivAt_singleCell_upper`,
  `tendsto_singleCell_upper_atTop`.
- **Discrete chain and 1D continuum PDE**: `IsParticleChainSolution`,
  `isParticleChainSolution_restSheet`,
  `isParticleChainSolution_migratingSheet`,
  `continuumVelocity`, `IsContinuumPDESolutionOn`.
- **Travelling wave ODE reduction**: `travWaveDensityRHS`,
  `travWavePolarityRHS`, `IsTravellingWaveODESolutionOn`,
  `waveVelocity`, `hasDerivAt_waveVelocity`,
  `travWaveRHS_eq_zero_iff`, `continuumVelocity_travellingWave`,
  `isContinuumPDESolutionOn_of_travellingWave`.
- **Auxiliary functions $g$ and $h$ and inverses**: `departingAux`,
  `bijOn_departingAux`, `departingAuxInv`,
  `hasDerivAt_departingAuxInv`, `collidingAux`,
  `bijOn_collidingAux`, `collidingAuxInv`,
  `hasDerivAt_collidingAuxInv`.
- **Polarisation wave S1 and $z \to -\infty$ asymptotics**: `speedS1`,
  `departingConstS1`, `densityS1`,
  `polarityS1`, `continuous_densityS1`,
  `contDiff_one_polarityS1`, `strictMono_polarityS1`,
  `isTravellingWaveODESolutionOn_Iio_S1`,
  `isTravellingWaveODESolutionOn_Ioi_S1`,
  `isContinuumPDESolutionOn_S1`,
  `tendsto_exp_mul_one_sub_densityS1_atBot`,
  `tendsto_exp_mul_deriv_densityS1_atBot`,
  `tendsto_exp_mul_deriv_polarityS1_atBot`,
  `tendsto_abs_exp_three_mul_deriv_densityS1_atBot`,
  `not_eventually_deriv_densityS1_le_exp_neg_three_speedS1`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2103.00756v1`):
- Section 2 (``, `lines 79–157`):
  - Active motility (``, `lines 84–91`) and single-cell ODE (`line 93`):
    `activeMotility`, `singleCellField`,
    `singleCellField_eq_zero_iff`.
  - Discrete particle chain (``, `lines 103–112`) and continuum PDE
    (``, `lines 115–123`): `IsParticleChainSolution`,
    `continuumVelocity`, `IsContinuumPDESolutionOn`.
  - Travelling wave ODE reduction (``, `lines 125–133`, and ``,
    `lines 325–328`): `IsTravellingWaveODESolutionOn`,
    `waveVelocity`, `hasDerivAt_waveVelocity`,
    `travWaveRHS_eq_zero_iff`,
    `isContinuumPDESolutionOn_of_travellingWave`.
  - Auxiliary functions $g, h$ (`lines 148, 207`) and polarisation wave S1 (`lines 136–149`):
    `departingAux`, `departingAuxInv`,
    `collidingAux`, `collidingAuxInv`,
    `speedS1`, `densityS1`, `polarityS1`,
    `isContinuumPDESolutionOn_S1`.
- Section 5.2 (`line 471`):
  - Asymptotic decay of $(R_1', A_1')$ as $z \to -\infty$:
    `tendsto_exp_mul_deriv_densityS1_atBot`,
    `tendsto_exp_mul_deriv_polarityS1_atBot`,
    `tendsto_abs_exp_three_mul_deriv_densityS1_atBot`.

## Formalization Notes

1. **Discrete spring-force subscript (`arXiv:2103.00756v1`, `main.tex` line 108)**:
   Equation `\eqref{equ_particle}` writes $\dot{x}_i = M(a_i) + \kappa (x_{i_1} - 2 x_i +
   x_{i - 1})$ with a typographical subscript $x_{i_1}$ for $x_{i + 1}$;
   `IsParticleChainSolution` uses $x_{i + 1} - 2 x_i + x_{i - 1}$.
2. **Asymptotic decay rate of the S1 wave derivative at $z \to -\infty$ (`arXiv:2103.00756v1`,
   `main.tex` line 471)**:
   Section 5.2 states that the derivative of the S1 wave decays as $z \to -\infty$ like
   $\exp(-3 s_1 z / \kappa)$. From $g(R_1(z)) = M - s_1 z / \kappa$ on $z < 0$, both $R_1'(z)$ and
   $A_1'(z)$ decay at the exact rate $\exp(-s_1 z / \kappa)$ with nonzero prefactors
   $(s_1 / \kappa) e^{M - 1}$ and $(1 - \alpha) e^{M - 1}$, so $|\exp(3 s_1 z / \kappa) R_1'(z)|
   \to +\infty$ as $z \to -\infty$ for all $\alpha \in (0, 1)$ and $\kappa > 0$
   (`tendsto_abs_exp_three_mul_deriv_densityS1_atBot`, specialized at
   $\alpha = 1 / 5, \kappa = 1$ in
   `not_eventually_deriv_densityS1_le_exp_neg_three_speedS1`). For open weights
   $\eta \in (0, -s_1 / \kappa)$, $e^{-\eta z} R_1'(z)$ still decays to $0$ as $z \to -\infty$.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2103_00756

/-! ### 1. Active motility step function -/

/-- Active migratory velocity step function $M(a) = 0$ for $a \le \alpha$ and $M(a) = 1$ for
$a > \alpha$, with threshold polarity $\alpha$. -/
noncomputable def activeMotility (α a : ℝ) : ℝ :=
  if a ≤ α then 0 else 1

/-- Definitional unfolding of `activeMotility`. -/
theorem activeMotility_def (α a : ℝ) : activeMotility α a = if a ≤ α then 0 else 1 := by rfl

@[simp, grind =]
theorem activeMotility_of_le {α a : ℝ} (h : a ≤ α) : activeMotility α a = 0 := by
  rw [activeMotility_def]; split_ifs; rfl

@[simp, grind =]
theorem activeMotility_of_gt {α a : ℝ} (h : α < a) : activeMotility α a = 1 := by
  rw [activeMotility_def]; split_ifs with hle; · linarith
  · rfl

/-- The active motility step function is nonnegative everywhere. -/
theorem activeMotility_nonneg (α a : ℝ) : 0 ≤ activeMotility α a := by
  rw [activeMotility_def]; split_ifs <;> norm_num

/-- The active motility step function is bounded above by $1$ everywhere. -/
theorem activeMotility_le_one (α a : ℝ) : activeMotility α a ≤ 1 := by
  rw [activeMotility_def]; split_ifs <;> norm_num

/-- Every value of `activeMotility` is either $0$ or $1$. -/
theorem activeMotility_eq_zero_or_one (α a : ℝ) :
    activeMotility α a = 0 ∨ activeMotility α a = 1 := by
  rcases le_or_gt a α with h | h
  · exact Or.inl (activeMotility_of_le h)
  · exact Or.inr (activeMotility_of_gt h)

/-- Away from $a = \alpha$, reflecting $a \mapsto 1 - a$ and $\alpha \mapsto 1 - \alpha$ satisfies
$M_{1 - \alpha}(1 - a) = 1 - M_\alpha(a)$. -/
theorem activeMotility_one_sub_of_ne {α a : ℝ} (hne : a ≠ α) :
    activeMotility (1 - α) (1 - a) = 1 - activeMotility α a := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [activeMotility_of_le h.le, activeMotility_of_gt (by linarith)]; ring
  · rw [activeMotility_of_gt h, activeMotility_of_le (by linarith)]; ring

/-! ### 2. Single-cell polarity ODE -/

/-- Right-hand side $-a + M(a)$ of the single-cell polarity ODE $\dot{a} = -a + M(a)$. -/
noncomputable def singleCellField (α a : ℝ) : ℝ :=
  -a + activeMotility α a

/-- Definitional unfolding of `singleCellField`. -/
theorem singleCellField_def (α a : ℝ) : singleCellField α a = -a + activeMotility α a := by rfl

@[simp, grind =]
theorem singleCellField_of_le {α a : ℝ} (h : a ≤ α) : singleCellField α a = -a := by
  simp [singleCellField_def, h]

@[simp, grind =]
theorem singleCellField_of_gt {α a : ℝ} (h : α < a) : singleCellField α a = 1 - a := by
  rw [singleCellField_def, activeMotility_of_gt h]; ring

/-- For $\alpha \in (0, 1)$, $\dot{a} = -a + M(a)$ has steady states precisely at $a = 0$ and
$a = 1$. -/
theorem singleCellField_eq_zero_iff {α a : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    singleCellField α a = 0 ↔ a = 0 ∨ a = 1 := by
  rcases le_or_gt a α with h | h
  · rw [singleCellField_of_le h]
    exact ⟨fun ha ↦ Or.inl (by linarith), fun ha ↦ by rcases ha with rfl | rfl <;> linarith⟩
  · rw [singleCellField_of_gt h]
    exact ⟨fun ha ↦ Or.inr (by linarith), fun ha ↦ by rcases ha with rfl | rfl <;> linarith⟩

/-- Sub-threshold invariance: if $0 \le \alpha$ and $a_0 \le \alpha$, then $a_0 e^{-t} \le \alpha$
for all $t \ge 0$. -/
theorem singleCell_lower_le_alpha {α a₀ t : ℝ} (hα : 0 ≤ α) (ha₀ : a₀ ≤ α) (ht : 0 ≤ t) :
    a₀ * Real.exp (-t) ≤ α := by
  rcases le_or_gt a₀ 0 with ha₀_neg | ha₀_pos
  · exact (mul_nonpos_of_nonpos_of_nonneg ha₀_neg (Real.exp_pos (-t)).le).trans hα
  · calc
      a₀ * Real.exp (-t) ≤ a₀ * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) ha₀_pos.le
      _ ≤ α := by linarith

/-- Explicit trajectory solution of $\dot{a} = -a + M(a)$ on $a_0 \le \alpha$ for $t \ge 0$. -/
theorem hasDerivAt_singleCell_lower {α a₀ t : ℝ} (hα : 0 ≤ α) (ha₀ : a₀ ≤ α) (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ a₀ * Real.exp (-s)) (singleCellField α (a₀ * Real.exp (-t))) t := by
  rw [singleCellField_of_le (singleCell_lower_le_alpha hα ha₀ ht)]
  simpa using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg |>.const_mul a₀

/-- Exponential relaxation $a_0 e^{-t} \to 0$ as $t \to +\infty$ on the non-polarised branch. -/
theorem tendsto_singleCell_lower_atTop (a₀ : ℝ) :
    Tendsto (fun s ↦ a₀ * Real.exp (-s)) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul a₀

/-- Super-threshold invariance: if $\alpha < 1$ and $\alpha < a_0$, then
$\alpha < 1 + (a_0 - 1) e^{-t}$ for all $t \ge 0$. -/
theorem alpha_lt_singleCell_upper {α a₀ t : ℝ} (hα : α < 1) (ha₀ : α < a₀) (ht : 0 ≤ t) :
    α < 1 + (a₀ - 1) * Real.exp (-t) := by
  rcases le_or_gt 1 a₀ with ha₀_ge | ha₀_lt
  · linarith [mul_nonneg (sub_nonneg.mpr ha₀_ge) (Real.exp_pos (-t)).le]
  · have hmul : (a₀ - 1) * 1 ≤ (a₀ - 1) * Real.exp (-t) :=
      mul_le_mul_of_nonpos_left (Real.exp_le_one_iff.mpr (by linarith)) (by linarith)
    linarith

/-- Explicit trajectory solution of $\dot{a} = -a + M(a)$ on $\alpha < a_0$ for $t \ge 0$. -/
theorem hasDerivAt_singleCell_upper {α a₀ t : ℝ} (hα : α < 1) (ha₀ : α < a₀) (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ 1 + (a₀ - 1) * Real.exp (-s))
      (singleCellField α (1 + (a₀ - 1) * Real.exp (-t))) t := by
  rw [singleCellField_of_gt (alpha_lt_singleCell_upper hα ha₀ ht)]
  have hexp : HasDerivAt (fun s ↦ (a₀ - 1) * Real.exp (-s)) (-((a₀ - 1) * Real.exp (-t))) t := by
    simpa using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg |>.const_mul (a₀ - 1)
  convert hexp.const_add 1 using 1
  ring

/-- Exponential relaxation $1 + (a_0 - 1) e^{-t} \to 1$ as $t \to +\infty$ on the polarised
branch. -/
theorem tendsto_singleCell_upper_atTop (a₀ : ℝ) :
    Tendsto (fun s ↦ 1 + (a₀ - 1) * Real.exp (-s)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun s ↦ (a₀ - 1) * Real.exp (-s)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (a₀ - 1)
  simpa using h0.const_add 1

/-! ### 3. Discrete 1D spring-coupled particle chain -/

/-- Classical solution predicate for the 1D chain of linearly spring-coupled cells
$\dot{a}_i = -a_i + \dot{x}_i$ and $\dot{x}_i = M(a_i) + \kappa (x_{i + 1} - 2 x_i + x_{i - 1})$
indexed by $i \in \mathbb{Z}$. -/
def IsParticleChainSolution (α κ : ℝ) (x a : ℝ → ℤ → ℝ) : Prop :=
  ∀ (t : ℝ) (i : ℤ), ∃ v : ℝ,
    HasDerivAt (fun s ↦ x s i) v t ∧
    HasDerivAt (fun s ↦ a s i) (-a t i + v) t ∧
    v = activeMotility α (a t i) + κ * (x t (i + 1) - 2 * x t i + x t (i - 1))

/-- Definitional unfolding of `IsParticleChainSolution`. -/
theorem isParticleChainSolution_def (α κ : ℝ) (x a : ℝ → ℤ → ℝ) :
    IsParticleChainSolution α κ x a = ∀ (t : ℝ) (i : ℤ), ∃ v : ℝ,
      HasDerivAt (fun s ↦ x s i) v t ∧ HasDerivAt (fun s ↦ a s i) (-a t i + v) t ∧
      v = activeMotility α (a t i) + κ * (x t (i + 1) - 2 * x t i + x t (i - 1)) := by rfl

@[simp, grind =]
theorem isParticleChainSolution_iff {α κ : ℝ} {x a : ℝ → ℤ → ℝ} :
    IsParticleChainSolution α κ x a ↔ ∀ (t : ℝ) (i : ℤ), ∃ v : ℝ,
      HasDerivAt (fun s ↦ x s i) v t ∧ HasDerivAt (fun s ↦ a s i) (-a t i + v) t ∧
      v = activeMotility α (a t i) + κ * (x t (i + 1) - 2 * x t i + x t (i - 1)) := by rfl

/-- Every uniformly spaced non-polarised rest sheet $x_i(t) = x_0 + d i$, $a_i(t) = 0$ solves the
discrete spring-coupled particle chain when $0 \le \alpha$. -/
theorem isParticleChainSolution_restSheet {α : ℝ} (hα : 0 ≤ α) (κ x₀ d : ℝ) :
    IsParticleChainSolution α κ (fun _ i ↦ x₀ + d * (i : ℝ)) (fun _ _ ↦ 0) := by
  intro t i
  refine ⟨0, hasDerivAt_const t _, by simpa using hasDerivAt_const t (0 : ℝ), ?_⟩
  rw [activeMotility_of_le hα]; push_cast; ring

/-- Every uniformly spaced polarised migrating sheet $x_i(t) = x_0 + t + d i$, $a_i(t) = 1$ solves
the discrete spring-coupled particle chain when $\alpha < 1$. -/
theorem isParticleChainSolution_migratingSheet {α : ℝ} (hα : α < 1) (κ x₀ d : ℝ) :
    IsParticleChainSolution α κ (fun t i ↦ x₀ + t + d * (i : ℝ)) (fun _ _ ↦ 1) := by
  intro t i
  refine ⟨1, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ ↦ x₀ + s) 1 t := by simpa using (hasDerivAt_id t).const_add x₀
    simpa using h1.add_const (d * (i : ℝ))
  · rw [show (-1 : ℝ) + 1 = 0 by ring]; exact hasDerivAt_const t (1 : ℝ)
  · rw [activeMotility_of_gt hα]; push_cast; ring

/-! ### 4. 1D continuum PDE model -/

/-- Continuum cell velocity field $v(x, t) = M(a(x, t)) - (\kappa / \rho(x, t)^3) \partial_x
\rho(x, t)$. -/
noncomputable def continuumVelocity (α κ : ℝ) (ρ a : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  activeMotility α (a x t) - κ / (ρ x t) ^ 3 * deriv (fun y ↦ ρ y t) x

/-- Definitional unfolding of `continuumVelocity`. -/
theorem continuumVelocity_def (α κ : ℝ) (ρ a : ℝ → ℝ → ℝ) (x t : ℝ) :
    continuumVelocity α κ ρ a x t =
      activeMotility α (a x t) - κ / (ρ x t) ^ 3 * deriv (fun y ↦ ρ y t) x := by rfl

/-- Classical solution predicate on $U \subseteq \mathbb{R} \times \mathbb{R}$ for the 1D continuum
PDE system $\partial_t \rho + \partial_x (\rho v) = 0$, $\partial_t a + v \partial_x a = -a + v$,
$v = M(a) - (\kappa / \rho^3) \partial_x \rho$ with $\rho > 0$. -/
def IsContinuumPDESolutionOn (α κ : ℝ) (U : Set (ℝ × ℝ)) (ρ a : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, (x, t) ∈ U →
    0 < ρ x t ∧ DifferentiableAt ℝ (fun y ↦ ρ y t) x ∧
    DifferentiableAt ℝ (fun y ↦ ρ y t * continuumVelocity α κ ρ a y t) x ∧
    DifferentiableAt ℝ (fun y ↦ a y t) x ∧
    HasDerivAt (fun s ↦ ρ x s) (-deriv (fun y ↦ ρ y t * continuumVelocity α κ ρ a y t) x) t ∧
    HasDerivAt (fun s ↦ a x s)
      (-continuumVelocity α κ ρ a x t * deriv (fun y ↦ a y t) x - a x t +
        continuumVelocity α κ ρ a x t) t

/-- Definitional unfolding of `IsContinuumPDESolutionOn`. -/
theorem isContinuumPDESolutionOn_def (α κ : ℝ) (U : Set (ℝ × ℝ)) (ρ a : ℝ → ℝ → ℝ) :
    IsContinuumPDESolutionOn α κ U ρ a = ∀ x t : ℝ, (x, t) ∈ U →
      0 < ρ x t ∧ DifferentiableAt ℝ (fun y ↦ ρ y t) x ∧
      DifferentiableAt ℝ (fun y ↦ ρ y t * continuumVelocity α κ ρ a y t) x ∧
      DifferentiableAt ℝ (fun y ↦ a y t) x ∧
      HasDerivAt (fun s ↦ ρ x s) (-deriv (fun y ↦ ρ y t * continuumVelocity α κ ρ a y t) x) t ∧
      HasDerivAt (fun s ↦ a x s)
        (-continuumVelocity α κ ρ a x t * deriv (fun y ↦ a y t) x - a x t +
          continuumVelocity α κ ρ a x t) t := by rfl

@[simp, grind =]
theorem isContinuumPDESolutionOn_iff {α κ : ℝ} {U : Set (ℝ × ℝ)} {ρ a : ℝ → ℝ → ℝ} :
    IsContinuumPDESolutionOn α κ U ρ a ↔ ∀ x t : ℝ, (x, t) ∈ U →
      0 < ρ x t ∧ DifferentiableAt ℝ (fun y ↦ ρ y t) x ∧
      DifferentiableAt ℝ (fun y ↦ ρ y t * continuumVelocity α κ ρ a y t) x ∧
      DifferentiableAt ℝ (fun y ↦ a y t) x ∧
      HasDerivAt (fun s ↦ ρ x s) (-deriv (fun y ↦ ρ y t * continuumVelocity α κ ρ a y t) x) t ∧
      HasDerivAt (fun s ↦ a x s)
        (-continuumVelocity α κ ρ a x t * deriv (fun y ↦ a y t) x - a x t +
          continuumVelocity α κ ρ a x t) t := by rfl

/-- Restricting the space-time domain preserves `IsContinuumPDESolutionOn`. -/
theorem isContinuumPDESolutionOn_mono {α κ : ℝ} {U V : Set (ℝ × ℝ)} {ρ a : ℝ → ℝ → ℝ}
    (hUV : U ⊆ V) (hsol : IsContinuumPDESolutionOn α κ V ρ a) :
    IsContinuumPDESolutionOn α κ U ρ a :=
  fun x t hxt ↦ hsol x t (hUV hxt)

/-! ### 5. Travelling wave ODE reduction -/

/-- Density ODE right-hand side $(R^2 / \kappa) ((M(A) - s) R + s)$ of the travelling wave system in
$z = x - s t$ normalised to unit rest density at $z = -\infty$. -/
noncomputable def travWaveDensityRHS (α κ s R A : ℝ) : ℝ :=
  R ^ 2 / κ * ((activeMotility α A - s) * R + s)

/-- Definitional unfolding of `travWaveDensityRHS`. -/
theorem travWaveDensityRHS_def (α κ s R A : ℝ) :
    travWaveDensityRHS α κ s R A = R ^ 2 / κ * ((activeMotility α A - s) * R + s) := by rfl

/-- Sub-threshold evaluation of `travWaveDensityRHS` when $A \le \alpha$. -/
theorem travWaveDensityRHS_of_le {α κ s R A : ℝ} (h : A ≤ α) :
    travWaveDensityRHS α κ s R A = R ^ 2 / κ * (s * (1 - R)) := by
  rw [travWaveDensityRHS_def, activeMotility_of_le h]; ring

/-- Super-threshold evaluation of `travWaveDensityRHS` when $\alpha < A$. -/
theorem travWaveDensityRHS_of_gt {α κ s R A : ℝ} (h : α < A) :
    travWaveDensityRHS α κ s R A = R ^ 2 / κ * ((1 - s) * R + s) := by
  rw [travWaveDensityRHS_def, activeMotility_of_gt h]

/-- Polarity ODE right-hand side $1 + ((A - s) / s) R$ of the travelling wave system. -/
noncomputable def travWavePolarityRHS (s R A : ℝ) : ℝ :=
  1 + (A - s) / s * R

/-- Definitional unfolding of `travWavePolarityRHS`. -/
theorem travWavePolarityRHS_def (s R A : ℝ) :
    travWavePolarityRHS s R A = 1 + (A - s) / s * R := by rfl

/-- Classical solution predicate on $S \subseteq \mathbb{R}$ for the travelling wave ODE system
$R' = (R^2 / \kappa) ((M(A) - s) R + s)$, $A' = 1 + ((A - s) / s) R$ with $R > 0$. -/
def IsTravellingWaveODESolutionOn (α κ s : ℝ) (S : Set ℝ) (R A : ℝ → ℝ) : Prop :=
  ∀ z ∈ S, 0 < R z ∧ HasDerivAt R (travWaveDensityRHS α κ s (R z) (A z)) z ∧
    HasDerivAt A (travWavePolarityRHS s (R z) (A z)) z

/-- Definitional unfolding of `IsTravellingWaveODESolutionOn`. -/
theorem isTravellingWaveODESolutionOn_def (α κ s : ℝ) (S : Set ℝ) (R A : ℝ → ℝ) :
    IsTravellingWaveODESolutionOn α κ s S R A = ∀ z ∈ S, 0 < R z ∧
      HasDerivAt R (travWaveDensityRHS α κ s (R z) (A z)) z ∧
      HasDerivAt A (travWavePolarityRHS s (R z) (A z)) z := by rfl

@[simp, grind =]
theorem isTravellingWaveODESolutionOn_iff {α κ s : ℝ} {S : Set ℝ} {R A : ℝ → ℝ} :
    IsTravellingWaveODESolutionOn α κ s S R A ↔ ∀ z ∈ S, 0 < R z ∧
      HasDerivAt R (travWaveDensityRHS α κ s (R z) (A z)) z ∧
      HasDerivAt A (travWavePolarityRHS s (R z) (A z)) z := by rfl

/-- Restricting the profile set preserves `IsTravellingWaveODESolutionOn`. -/
theorem isTravellingWaveODESolutionOn_mono {α κ s : ℝ} {S T : Set ℝ} {R A : ℝ → ℝ}
    (hST : S ⊆ T) (hsol : IsTravellingWaveODESolutionOn α κ s T R A) :
    IsTravellingWaveODESolutionOn α κ s S R A :=
  fun z hz ↦ hsol z (hST hz)

/-- Travelling wave ODE solutions on two profile sets combine on their union. -/
theorem isTravellingWaveODESolutionOn_union {α κ s : ℝ} {S₁ S₂ : Set ℝ} {R A : ℝ → ℝ}
    (h₁ : IsTravellingWaveODESolutionOn α κ s S₁ R A)
    (h₂ : IsTravellingWaveODESolutionOn α κ s S₂ R A) :
    IsTravellingWaveODESolutionOn α κ s (S₁ ∪ S₂) R A := by
  rintro z (hz | hz); · exact h₁ z hz
  · exact h₂ z hz

/-- Travelling wave velocity profile $V(z) = s (1 - 1 / R(z))$. -/
noncomputable def waveVelocity (s : ℝ) (R : ℝ → ℝ) (z : ℝ) : ℝ :=
  s * (1 - 1 / R z)

/-- Definitional unfolding of `waveVelocity`. -/
theorem waveVelocity_def (s : ℝ) (R : ℝ → ℝ) (z : ℝ) :
    waveVelocity s R z = s * (1 - 1 / R z) := by rfl

/-- Differentiating $V(z) = s (1 - 1 / R(z))$ yields $V'(z) = s R'(z) / R(z)^2$ whenever
$R(z) \ne 0$. -/
theorem hasDerivAt_waveVelocity {s R' z : ℝ} {R : ℝ → ℝ} (hRz : R z ≠ 0)
    (hR : HasDerivAt R R' z) :
    HasDerivAt (waveVelocity s R) (s * R' / (R z) ^ 2) z := by
  convert ((hasDerivAt_const z (1 : ℝ)).sub (hR.inv hRz)).const_mul s using 1
  · ext w; simp [waveVelocity_def, one_div]
  · ring

/-- Stationary-point classification for the travelling wave ODE system: for $\alpha \in (0, 1)$,
$\kappa \ne 0$, and $s \notin \{0, 1\}$, the equilibria are precisely $(1, 0)$ and
$(s / (s - 1), 1)$. -/
theorem travWaveRHS_eq_zero_iff {α κ s R A : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : κ ≠ 0)
    (hs₀ : s ≠ 0) (hs₁ : s ≠ 1) :
    travWaveDensityRHS α κ s R A = 0 ∧ travWavePolarityRHS s R A = 0 ↔
      (R = 1 ∧ A = 0) ∨ (R = s / (s - 1) ∧ A = 1) := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs₁
  constructor
  · rintro ⟨hdens, hpol⟩
    rw [travWaveDensityRHS_def] at hdens
    rw [travWavePolarityRHS_def] at hpol
    have hR : R ≠ 0 := by rintro rfl; simp at hpol
    have h1 : (activeMotility α A - s) * R + s = 0 :=
      (mul_eq_zero.mp hdens).resolve_left (div_ne_zero (pow_ne_zero 2 hR) hκ)
    have h2 : (A - s) * R + s = 0 := by
      have hmul : s * (1 + (A - s) / s * R) = 0 := by rw [hpol, mul_zero]
      have hdiv : s * ((A - s) / s * R) = (A - s) * R := by field_simp
      linarith
    have hsc : singleCellField α A = 0 := by
      have hMA : activeMotility α A - A = 0 :=
        (mul_eq_zero.mp (show (activeMotility α A - A) * R = 0 by linarith)).resolve_right hR
      rw [singleCellField_def]; linarith
    rcases (singleCellField_eq_zero_iff hα₀ hα₁).mp hsc with rfl | rfl
    · refine Or.inl ⟨?_, rfl⟩
      have h1R : 1 - R = 0 :=
        (mul_eq_zero.mp (show s * (1 - R) = 0 by linarith)).resolve_left hs₀
      linarith
    · exact Or.inr ⟨eq_div_of_mul_eq hs1' (by linarith), rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [travWaveDensityRHS_def, travWavePolarityRHS_def, activeMotility_of_le hα₀.le]
      exact ⟨by ring, by field_simp; ring⟩
    · rw [travWaveDensityRHS_def, travWavePolarityRHS_def, activeMotility_of_gt hα₁]
      exact ⟨by field_simp; ring, by field_simp; ring⟩

/-- Pointwise velocity reduction: for any solution $(R, A)$ of the travelling wave ODE system on $S$
with $\kappa \ne 0$, the continuum velocity of $\rho(x, t) = R(x - s t)$, $a(x, t) = A(x - s t)$ at
any $(x, t)$ with $x - s t \in S$ equals $V(x - s t) = s (1 - 1 / R(x - s t))$. -/
theorem continuumVelocity_travellingWave {α κ s : ℝ} {S : Set ℝ} {R A : ℝ → ℝ} (hκ : κ ≠ 0)
    (hsol : IsTravellingWaveODESolutionOn α κ s S R A) {x t : ℝ} (hz : x - s * t ∈ S) :
    continuumVelocity α κ (fun y τ ↦ R (y - s * τ)) (fun y τ ↦ A (y - s * τ)) x t =
      waveVelocity s R (x - s * t) := by
  obtain ⟨hRpos, hR', _⟩ := hsol (x - s * t) hz
  have hRne : R (x - s * t) ≠ 0 := hRpos.ne'
  have hx : HasDerivAt (fun y ↦ R (y - s * t))
      (travWaveDensityRHS α κ s (R (x - s * t)) (A (x - s * t))) x := by
    simpa [Function.comp_def] using hR'.comp x ((hasDerivAt_id x).sub_const (s * t))
  rw [continuumVelocity_def, hx.deriv, travWaveDensityRHS_def, waveVelocity_def]
  field_simp; ring

/-- PDE-to-ODE reduction: if $(R, A)$ solves the travelling wave ODE system on an open set $S
\subseteq \mathbb{R}$ with $\kappa \ne 0$ and $s \ne 0$, then $\rho(x, t) = R(x - s t)$ and
$a(x, t) = A(x - s t)$ solve the continuum PDE system on $\{(x, t) \mid x - s t \in S\}$. -/
theorem isContinuumPDESolutionOn_of_travellingWave {α κ s : ℝ} {S : Set ℝ} {R A : ℝ → ℝ}
    (hS : IsOpen S) (hκ : κ ≠ 0) (hs : s ≠ 0)
    (hsol : IsTravellingWaveODESolutionOn α κ s S R A) :
    IsContinuumPDESolutionOn α κ {p : ℝ × ℝ | p.1 - s * p.2 ∈ S}
      (fun x t ↦ R (x - s * t)) (fun x t ↦ A (x - s * t)) := by
  intro x t hz
  change x - s * t ∈ S at hz
  obtain ⟨hRpos, hR', hA'⟩ := hsol (x - s * t) hz
  have hRne : R (x - s * t) ≠ 0 := hRpos.ne'
  have hρx : HasDerivAt (fun y ↦ R (y - s * t))
      (travWaveDensityRHS α κ s (R (x - s * t)) (A (x - s * t))) x := by
    simpa [Function.comp_def] using hR'.comp x ((hasDerivAt_id x).sub_const (s * t))
  have hax : HasDerivAt (fun y ↦ A (y - s * t))
      (travWavePolarityRHS s (R (x - s * t)) (A (x - s * t))) x := by
    simpa [Function.comp_def] using hA'.comp x ((hasDerivAt_id x).sub_const (s * t))
  have hev : (fun y ↦ R (y - s * t) *
      continuumVelocity α κ (fun u τ ↦ R (u - s * τ)) (fun u τ ↦ A (u - s * τ)) y t) =ᶠ[𝓝 x]
      (fun y ↦ s * (R (y - s * t) - 1)) := by
    filter_upwards [(hS.preimage (continuous_id.sub continuous_const)).mem_nhds hz] with y hy
    have hyS : y - s * t ∈ S := hy
    rw [continuumVelocity_travellingWave hκ hsol hyS, waveVelocity_def]
    have hRy : R (y - s * t) ≠ 0 := (hsol (y - s * t) hyS).1.ne'
    field_simp
  have hflux : HasDerivAt (fun y ↦ R (y - s * t) *
      continuumVelocity α κ (fun u τ ↦ R (u - s * τ)) (fun u τ ↦ A (u - s * τ)) y t)
      (s * travWaveDensityRHS α κ s (R (x - s * t)) (A (x - s * t))) x :=
    ((hρx.sub_const 1).const_mul s).congr_of_eventuallyEq hev
  have ht_inner : HasDerivAt (fun τ ↦ x - s * τ) (-s) t := by
    convert (hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul s) using 1
    · rfl
    · ring
  have hρt : HasDerivAt (fun τ ↦ R (x - s * τ))
      (-(s * travWaveDensityRHS α κ s (R (x - s * t)) (A (x - s * t)))) t := by
    convert hR'.comp t ht_inner using 1
    · rfl
    · ring
  have hat : HasDerivAt (fun τ ↦ A (x - s * τ))
      (-waveVelocity s R (x - s * t) * travWavePolarityRHS s (R (x - s * t)) (A (x - s * t)) -
        A (x - s * t) + waveVelocity s R (x - s * t)) t := by
    convert hA'.comp t ht_inner using 1
    · rfl
    · rw [waveVelocity_def, travWavePolarityRHS_def]; field_simp; ring
  refine ⟨hRpos, hρx.differentiableAt, hflux.differentiableAt, hax.differentiableAt, ?_, ?_⟩
  · rwa [hflux.deriv]
  · rwa [continuumVelocity_travellingWave hκ hsol hz, hax.deriv]

/-! ### 6. Auxiliary functions $g$ (`departingAux`) and $h$ (`collidingAux`) and their inverses -/

/-- Auxiliary function $g(y) = 1 / y + \log(1 / y - 1)$ on $y \in (0, 1)$. -/
noncomputable def departingAux (y : ℝ) : ℝ :=
  1 / y + Real.log (1 / y - 1)

/-- Definitional unfolding of `departingAux`. -/
theorem departingAux_def (y : ℝ) : departingAux y = 1 / y + Real.log (1 / y - 1) := by rfl

/-- Derivative formula $g'(y) = -1 / (y^2 (1 - y))$ on $(0, 1)$. -/
theorem hasDerivAt_departingAux {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    HasDerivAt departingAux (-1 / (y ^ 2 * (1 - y))) y := by
  have hy_ne : y ≠ 0 := hy0.ne'
  have h1y_pos : 0 < 1 / y - 1 := sub_pos.mpr ((one_lt_div hy0).mpr hy1)
  have hinv : HasDerivAt (fun u ↦ 1 / u) (-(1 / y ^ 2)) y := by
    simpa [one_div] using hasDerivAt_inv hy_ne
  have hlog : HasDerivAt (fun u ↦ Real.log (1 / u - 1)) (-(1 / y ^ 2) / (1 / y - 1)) y :=
    (hinv.sub_const 1).log h1y_pos.ne'
  have h1my : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.ne'
  convert hinv.add hlog using 1
  · ext u; exact departingAux_def u
  · field_simp; ring

/-- `departingAux` is continuous on $(0, 1)$. -/
theorem continuousOn_departingAux : ContinuousOn departingAux (Set.Ioo 0 1) :=
  fun _ hy ↦ (hasDerivAt_departingAux hy.1 hy.2).continuousAt.continuousWithinAt

/-- `departingAux` is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_departingAux : StrictAntiOn departingAux (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have hinv : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx.1 hxy
  have hpos : 0 < 1 / y - 1 := sub_pos.mpr ((one_lt_div hy.1).mpr hy.2)
  exact add_lt_add hinv (Real.log_lt_log hpos (by linarith))

/-- As $y \to 0^+$, $g(y) \to +\infty$. -/
theorem tendsto_departingAux_zero_right : Tendsto departingAux (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun y : ℝ ↦ 1 / y) (𝓝[>] 0) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hinv
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with y ⟨hy0, hy2⟩
  have h2 : 2 < 1 / y := (lt_div_iff₀ hy0).mpr (by linarith)
  have hlog : 0 ≤ Real.log (1 / y - 1) := Real.log_nonneg (by linarith)
  rw [departingAux_def]; linarith

/-- As $y \to 1^-$, $g(y) \to -\infty$. -/
theorem tendsto_departingAux_one_left : Tendsto departingAux (𝓝[<] 1) atBot := by
  have hinv : Tendsto (fun y : ℝ ↦ 1 / y) (𝓝[<] 1) (𝓝 1) := by
    simpa [one_div] using (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hsub_nhds : Tendsto (fun y : ℝ ↦ 1 / y - 1) (𝓝[<] 1) (𝓝 0) := by
    simpa using hinv.sub_const 1
  have hsub_pos : Tendsto (fun y : ℝ ↦ 1 / y - 1) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
    exact sub_pos.mpr ((one_lt_div hy.1).mpr hy.2)
  exact (hinv.add_atBot (Real.tendsto_log_nhdsGT_zero.comp hsub_pos)).congr
    fun y ↦ (departingAux_def y).symm

/-- `departingAux` restricts to a bijection from $(0, 1)$ onto $\mathbb{R}$. -/
theorem bijOn_departingAux : Set.BijOn departingAux (Set.Ioo 0 1) Set.univ := by
  refine ⟨Set.mapsTo_univ _ _, strictAntiOn_departingAux.injOn, fun w _ ↦ ?_⟩
  obtain ⟨a, hwa, ha0, ha_half⟩ :=
    ((tendsto_departingAux_zero_right.eventually_ge_atTop w).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨b, hbw, hab, hb1⟩ :=
    ((tendsto_departingAux_one_left.eventually_le_atBot w).and
      (Ioo_mem_nhdsLT (show a < 1 by linarith))).exists
  have hIcc : Set.Icc a b ⊆ Set.Ioo 0 1 := fun u hu ↦ ⟨ha0.trans_le hu.1, hu.2.trans_lt hb1⟩
  obtain ⟨y, hy_ab, hyw⟩ := intermediate_value_Icc' hab.le
    (continuousOn_departingAux.mono hIcc) ⟨hbw, hwa⟩
  exact ⟨y, hIcc hy_ab, hyw⟩

/-- Global inverse $g^{-1} : \mathbb{R} \to (0, 1)$ of `departingAux` on $(0, 1)$. -/
noncomputable def departingAuxInv (w : ℝ) : ℝ :=
  Function.invFunOn departingAux (Set.Ioo 0 1) w

/-- Definitional unfolding of `departingAuxInv`. -/
theorem departingAuxInv_def (w : ℝ) :
    departingAuxInv w = Function.invFunOn departingAux (Set.Ioo 0 1) w := by rfl

/-- Every value of `departingAuxInv` lies strictly in $(0, 1)$. -/
theorem departingAuxInv_mem_Ioo (w : ℝ) : departingAuxInv w ∈ Set.Ioo 0 1 :=
  bijOn_departingAux.surjOn.mapsTo_invFunOn (Set.mem_univ w)

/-- `departingAuxInv` is strictly positive everywhere. -/
theorem departingAuxInv_pos (w : ℝ) : 0 < departingAuxInv w :=
  (departingAuxInv_mem_Ioo w).1

/-- `departingAuxInv` is strictly less than $1$ everywhere. -/
theorem departingAuxInv_lt_one (w : ℝ) : departingAuxInv w < 1 :=
  (departingAuxInv_mem_Ioo w).2

@[simp, grind =]
theorem departingAux_departingAuxInv (w : ℝ) : departingAux (departingAuxInv w) = w :=
  bijOn_departingAux.surjOn.rightInvOn_invFunOn (Set.mem_univ w)

@[simp, grind =]
theorem departingAuxInv_departingAux {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    departingAuxInv (departingAux y) = y :=
  bijOn_departingAux.injOn.leftInvOn_invFunOn ⟨hy0, hy1⟩

/-- `departingAuxInv` is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_departingAuxInv : StrictAnti departingAuxInv := by
  intro w₁ w₂ hw
  by_contra! hle
  have hanti := strictAntiOn_departingAux.antitoneOn (departingAuxInv_mem_Ioo w₁)
    (departingAuxInv_mem_Ioo w₂) hle
  rw [departingAux_departingAuxInv, departingAux_departingAuxInv] at hanti
  linarith

/-- `departingAuxInv` is continuous on $\mathbb{R}$. -/
theorem continuous_departingAuxInv : Continuous departingAuxInv := by
  rw [continuous_iff_continuousAt]
  intro w
  rw [ContinuousAt, tendsto_order]
  have hy0 : 0 < departingAuxInv w := departingAuxInv_pos w
  have hy1 : departingAuxInv w < 1 := departingAuxInv_lt_one w
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let a' : ℝ := max a (departingAuxInv w / 2)
    have ha'0 : 0 < a' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have ha'y : a' < departingAuxInv w := max_lt ha (by linarith)
    have ha'1 : a' < 1 := ha'y.trans hy1
    have hw_lt : w < departingAux a' := by
      simpa [departingAux_departingAuxInv] using
        strictAntiOn_departingAux ⟨ha'0, ha'1⟩ ⟨hy0, hy1⟩ ha'y
    filter_upwards [Iio_mem_nhds hw_lt] with u hu
    have hu_gt : a' < departingAuxInv u := by
      simpa [departingAuxInv_departingAux ha'0 ha'1] using strictAnti_departingAuxInv hu
    exact (le_max_left _ _).trans_lt hu_gt
  · let b' : ℝ := min b ((departingAuxInv w + 1) / 2)
    have hyb' : departingAuxInv w < b' := lt_min hb (by linarith)
    have hb'0 : 0 < b' := hy0.trans hyb'
    have hb'1 : b' < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hw_gt : departingAux b' < w := by
      simpa [departingAux_departingAuxInv] using
        strictAntiOn_departingAux ⟨hy0, hy1⟩ ⟨hb'0, hb'1⟩ hyb'
    filter_upwards [Ioi_mem_nhds hw_gt] with u hu
    have hu_lt : departingAuxInv u < b' := by
      simpa [departingAuxInv_departingAux hb'0 hb'1] using strictAnti_departingAuxInv hu
    exact hu_lt.trans_le (min_le_left _ _)

/-- Inverse derivative formula $(g^{-1})'(w) = -g^{-1}(w)^2 (1 - g^{-1}(w))$ on $\mathbb{R}$. -/
theorem hasDerivAt_departingAuxInv (w : ℝ) :
    HasDerivAt departingAuxInv (-(departingAuxInv w) ^ 2 * (1 - departingAuxInv w)) w := by
  have hy0 : 0 < departingAuxInv w := departingAuxInv_pos w
  have hy1 : departingAuxInv w < 1 := departingAuxInv_lt_one w
  have hf := hasDerivAt_departingAux hy0 hy1
  have hf' : -1 / ((departingAuxInv w) ^ 2 * (1 - departingAuxInv w)) ≠ 0 :=
    div_ne_zero (by norm_num) (mul_pos (sq_pos_of_pos hy0) (sub_pos.mpr hy1)).ne'
  convert hf.of_local_left_inverse continuous_departingAuxInv.continuousAt hf'
    (Eventually.of_forall departingAux_departingAuxInv) using 1
  field_simp

/-- As $w \to -\infty$, $g^{-1}(w) \to 1$. -/
theorem tendsto_departingAuxInv_atBot : Tendsto departingAuxInv atBot (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_,
    fun b hb ↦ Eventually.of_forall fun w ↦ (departingAuxInv_lt_one w).trans hb⟩
  let a' : ℝ := max a (1 / 2)
  have ha'0 : 0 < a' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have ha'1 : a' < 1 := max_lt ha (by norm_num)
  filter_upwards [eventually_lt_atBot (departingAux a')] with w hw
  have hlt : a' < departingAuxInv w := by
    simpa [departingAuxInv_departingAux ha'0 ha'1] using strictAnti_departingAuxInv hw
  exact (le_max_left _ _).trans_lt hlt

/-- As $w \to +\infty$, $g^{-1}(w) \to 0$. -/
theorem tendsto_departingAuxInv_atTop : Tendsto departingAuxInv atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun w ↦ ha.trans (departingAuxInv_pos w), fun b hb ↦ ?_⟩
  let b' : ℝ := min b (1 / 2)
  have hb'0 : 0 < b' := lt_min hb (by norm_num)
  have hb'1 : b' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  filter_upwards [eventually_gt_atTop (departingAux b')] with w hw
  have hlt : departingAuxInv w < b' := by
    simpa [departingAuxInv_departingAux hb'0 hb'1] using strictAnti_departingAuxInv hw
  exact hlt.trans_le (min_le_left _ _)

/-- Auxiliary function $h(y) = 1 / y + \log(1 - 1 / y)$ on $y \in (1, \infty)$. -/
noncomputable def collidingAux (y : ℝ) : ℝ :=
  1 / y + Real.log (1 - 1 / y)

/-- Definitional unfolding of `collidingAux`. -/
theorem collidingAux_def (y : ℝ) : collidingAux y = 1 / y + Real.log (1 - 1 / y) := by rfl

/-- For every $y > 1$, $h(y) < 0$. -/
theorem collidingAux_neg {y : ℝ} (hy : 1 < y) : collidingAux y < 0 := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have h1y_lt : 1 / y < 1 := (div_lt_one hy0).mpr hy
  have h1y_pos : 0 < 1 / y := one_div_pos.mpr hy0
  have hlog := Real.log_lt_sub_one_of_pos (show 0 < 1 - 1 / y by linarith) (by linarith)
  rw [collidingAux_def]; linarith

/-- Derivative formula $h'(y) = 1 / (y^2 (y - 1))$ on $(1, \infty)$. -/
theorem hasDerivAt_collidingAux {y : ℝ} (hy : 1 < y) :
    HasDerivAt collidingAux (1 / (y ^ 2 * (y - 1))) y := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hy_ne : y ≠ 0 := hy0.ne'
  have hy1_ne : y - 1 ≠ 0 := (sub_pos.mpr hy).ne'
  have harg_pos : 0 < 1 - 1 / y := sub_pos.mpr ((div_lt_one hy0).mpr hy)
  have hinv : HasDerivAt (fun u ↦ 1 / u) (-(1 / y ^ 2)) y := by
    simpa [one_div] using hasDerivAt_inv hy_ne
  have hsub : HasDerivAt (fun u ↦ 1 - 1 / u) (1 / y ^ 2) y := by
    convert (hasDerivAt_const y (1 : ℝ)).sub hinv using 1; ring
  have hlog : HasDerivAt (fun u ↦ Real.log (1 - 1 / u)) ((1 / y ^ 2) / (1 - 1 / y)) y :=
    hsub.log harg_pos.ne'
  convert hinv.add hlog using 1
  · ext u; exact collidingAux_def u
  · field_simp; ring

/-- `collidingAux` is continuous on $(1, \infty)$. -/
theorem continuousOn_collidingAux : ContinuousOn collidingAux (Set.Ioi 1) :=
  fun _ hy ↦ (hasDerivAt_collidingAux hy).continuousAt.continuousWithinAt

/-- `collidingAux` is strictly increasing on $(1, \infty)$. -/
theorem strictMonoOn_collidingAux : StrictMonoOn collidingAux (Set.Ioi 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1) continuousOn_collidingAux fun y hy ↦ ?_
  rw [interior_Ioi] at hy
  rw [(hasDerivAt_collidingAux hy).deriv]
  exact div_pos one_pos (mul_pos (sq_pos_of_pos (zero_lt_one.trans hy)) (sub_pos.mpr hy))

/-- As $y \to 1^+$, $h(y) \to -\infty$. -/
theorem tendsto_collidingAux_one_right : Tendsto collidingAux (𝓝[>] 1) atBot := by
  have hinv : Tendsto (fun y : ℝ ↦ 1 / y) (𝓝[>] 1) (𝓝 1) := by
    simpa [one_div] using (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hsub_nhds : Tendsto (fun y : ℝ ↦ 1 - 1 / y) (𝓝[>] 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hsub_pos : Tendsto (fun y : ℝ ↦ 1 - 1 / y) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 1 < y)
    exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hy)).mpr hy)
  exact (hinv.add_atBot (Real.tendsto_log_nhdsGT_zero.comp hsub_pos)).congr
    fun y ↦ (collidingAux_def y).symm

/-- As $y \to +\infty$, $h(y) \to 0$. -/
theorem tendsto_collidingAux_atTop : Tendsto collidingAux atTop (𝓝 0) := by
  have hinv : Tendsto (fun y : ℝ ↦ 1 / y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsub : Tendsto (fun y : ℝ ↦ 1 - 1 / y) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hlog : Tendsto (fun y : ℝ ↦ Real.log (1 - 1 / y)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hsub
  exact (by simpa using hinv.add hlog :
    Tendsto (fun y ↦ 1 / y + Real.log (1 - 1 / y)) atTop (𝓝 0)).congr
    fun y ↦ (collidingAux_def y).symm

/-- `collidingAux` restricts to a bijection from $(1, \infty)$ onto $(-\infty, 0)$. -/
theorem bijOn_collidingAux : Set.BijOn collidingAux (Set.Ioi 1) (Set.Iio 0) := by
  refine ⟨fun _ hy ↦ collidingAux_neg hy, strictMonoOn_collidingAux.injOn, fun w (hw : w < 0) ↦ ?_⟩
  obtain ⟨a, haw, ha1, _⟩ :=
    ((tendsto_collidingAux_one_right.eventually_le_atBot w).and
      (Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2))).exists
  obtain ⟨b, hwb, (hab : a < b)⟩ :=
    ((tendsto_collidingAux_atTop.eventually (Ioi_mem_nhds hw)).and (eventually_gt_atTop a)).exists
  have hIcc : Set.Icc a b ⊆ Set.Ioi 1 := fun u hu ↦ ha1.trans_le hu.1
  obtain ⟨y, hy_ab, hyw⟩ := intermediate_value_Icc hab.le
    (continuousOn_collidingAux.mono hIcc) ⟨haw, hwb.le⟩
  exact ⟨y, hIcc hy_ab, hyw⟩

/-- Inverse $h^{-1} : (-\infty, 0) \to (1, \infty)$ of `collidingAux` on $(1, \infty)$. -/
noncomputable def collidingAuxInv (w : ℝ) : ℝ :=
  Function.invFunOn collidingAux (Set.Ioi 1) w

/-- Definitional unfolding of `collidingAuxInv`. -/
theorem collidingAuxInv_def (w : ℝ) :
    collidingAuxInv w = Function.invFunOn collidingAux (Set.Ioi 1) w := by rfl

/-- For every $w < 0$, $h^{-1}(w) > 1$. -/
theorem one_lt_collidingAuxInv {w : ℝ} (hw : w < 0) : 1 < collidingAuxInv w :=
  bijOn_collidingAux.surjOn.mapsTo_invFunOn hw

@[simp, grind =]
theorem collidingAux_collidingAuxInv {w : ℝ} (hw : w < 0) :
    collidingAux (collidingAuxInv w) = w :=
  bijOn_collidingAux.surjOn.rightInvOn_invFunOn hw

@[simp, grind =]
theorem collidingAuxInv_collidingAux {y : ℝ} (hy : 1 < y) :
    collidingAuxInv (collidingAux y) = y :=
  bijOn_collidingAux.injOn.leftInvOn_invFunOn hy

/-- `collidingAuxInv` is strictly increasing on $(-\infty, 0)$. -/
theorem strictMonoOn_collidingAuxInv : StrictMonoOn collidingAuxInv (Set.Iio 0) := by
  intro w₁ (hw₁ : w₁ < 0) w₂ (hw₂ : w₂ < 0) hw
  by_contra! hle
  have hmono := strictMonoOn_collidingAux.monotoneOn (one_lt_collidingAuxInv hw₂)
    (one_lt_collidingAuxInv hw₁) hle
  rw [collidingAux_collidingAuxInv hw₂, collidingAux_collidingAuxInv hw₁] at hmono
  linarith

private theorem continuousAt_collidingAuxInv {w : ℝ} (hw : w < 0) :
    ContinuousAt collidingAuxInv w := by
  rw [ContinuousAt, tendsto_order]
  have hy1 : 1 < collidingAuxInv w := one_lt_collidingAuxInv hw
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let a' : ℝ := max a ((1 + collidingAuxInv w) / 2)
    have ha'1 : 1 < a' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have ha'y : a' < collidingAuxInv w := max_lt ha (by linarith)
    have hw_gt : collidingAux a' < w := by
      simpa [collidingAux_collidingAuxInv hw] using strictMonoOn_collidingAux ha'1 hy1 ha'y
    filter_upwards [Ioi_mem_nhds hw_gt, Iio_mem_nhds hw] with u hu hu0
    have hu_gt : a' < collidingAuxInv u := by
      simpa [collidingAuxInv_collidingAux ha'1] using
        strictMonoOn_collidingAuxInv (collidingAux_neg ha'1) hu0 hu
    exact (le_max_left _ _).trans_lt hu_gt
  · let b' : ℝ := min b (collidingAuxInv w + 1)
    have hyb' : collidingAuxInv w < b' := lt_min hb (by linarith)
    have hb'1 : 1 < b' := hy1.trans hyb'
    have hw_lt : w < collidingAux b' := by
      simpa [collidingAux_collidingAuxInv hw] using strictMonoOn_collidingAux hy1 hb'1 hyb'
    filter_upwards [Iio_mem_nhds hw_lt] with u hu
    have hu0 : u < 0 := hu.trans (collidingAux_neg hb'1)
    have hu_lt : collidingAuxInv u < b' := by
      simpa [collidingAuxInv_collidingAux hb'1] using
        strictMonoOn_collidingAuxInv hu0 (collidingAux_neg hb'1) hu
    exact hu_lt.trans_le (min_le_left _ _)

/-- `collidingAuxInv` is continuous on $(-\infty, 0)$. -/
theorem continuousOn_collidingAuxInv : ContinuousOn collidingAuxInv (Set.Iio 0) :=
  fun _ hw ↦ (continuousAt_collidingAuxInv hw).continuousWithinAt

/-- Inverse derivative formula $(h^{-1})'(w) = h^{-1}(w)^2 (h^{-1}(w) - 1)$ on $(-\infty, 0)$. -/
theorem hasDerivAt_collidingAuxInv {w : ℝ} (hw : w < 0) :
    HasDerivAt collidingAuxInv ((collidingAuxInv w) ^ 2 * (collidingAuxInv w - 1)) w := by
  have hy1 : 1 < collidingAuxInv w := one_lt_collidingAuxInv hw
  have hf := hasDerivAt_collidingAux hy1
  have hf' : 1 / ((collidingAuxInv w) ^ 2 * (collidingAuxInv w - 1)) ≠ 0 :=
    div_ne_zero one_ne_zero
      (mul_pos (sq_pos_of_pos (zero_lt_one.trans hy1)) (sub_pos.mpr hy1)).ne'
  have hev : ∀ᶠ u in 𝓝 w, collidingAux (collidingAuxInv u) = u := by
    filter_upwards [Iio_mem_nhds hw] with u hu
    exact collidingAux_collidingAuxInv hu
  convert hf.of_local_left_inverse (continuousAt_collidingAuxInv hw) hf' hev using 1
  field_simp

/-- As $w \to -\infty$, $h^{-1}(w) \to 1$. -/
theorem tendsto_collidingAuxInv_atBot : Tendsto collidingAuxInv atBot (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with w hw
    exact ha.trans (one_lt_collidingAuxInv hw)
  · let b' : ℝ := min b 2
    have hb'1 : 1 < b' := lt_min hb (by norm_num)
    filter_upwards [eventually_lt_atBot (collidingAux b')] with w hw
    have hw0 : w < 0 := hw.trans (collidingAux_neg hb'1)
    have hlt : collidingAuxInv w < b' := by
      simpa [collidingAuxInv_collidingAux hb'1] using
        strictMonoOn_collidingAuxInv hw0 (collidingAux_neg hb'1) hw
    exact hlt.trans_le (min_le_left _ _)

/-- As $w \to 0^-$, $h^{-1}(w) \to +\infty$. -/
theorem tendsto_collidingAuxInv_zero_left : Tendsto collidingAuxInv (𝓝[<] 0) atTop := by
  rw [tendsto_atTop]
  intro b
  let b' : ℝ := max b 2
  have hb'1 : 1 < b' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  filter_upwards [Ioo_mem_nhdsLT (collidingAux_neg hb'1)] with w hw
  have hle : b' ≤ collidingAuxInv w := by
    simpa [collidingAuxInv_collidingAux hb'1] using
      (strictMonoOn_collidingAuxInv (collidingAux_neg hb'1) hw.2 hw.1).le
  exact (le_max_left _ _).trans hle

/-! ### 7. Explicit Polarisation Wave S1 and $z \to -\infty$ Decay Rate -/

/-- Wave speed $s_1 = -\sqrt{\kappa (1 / \alpha - 1)}$ of the departing-sheet polarisation wave
S1. -/
noncomputable def speedS1 (α κ : ℝ) : ℝ :=
  -Real.sqrt (κ * (1 / α - 1))

/-- Definitional unfolding of `speedS1`. -/
theorem speedS1_def (α κ : ℝ) : speedS1 α κ = -Real.sqrt (κ * (1 / α - 1)) := by rfl

/-- Integration constant $M = g(s_1 / (s_1 - 1))$ matching the S1 density profile across $z = 0$. -/
noncomputable def departingConstS1 (α κ : ℝ) : ℝ :=
  departingAux (speedS1 α κ / (speedS1 α κ - 1))

/-- Definitional unfolding of `departingConstS1`. -/
theorem departingConstS1_def (α κ : ℝ) :
    departingConstS1 α κ = departingAux (speedS1 α κ / (speedS1 α κ - 1)) := by rfl

/-- Density profile $R_1(z)$ of the polarisation wave S1 triggered by a departing cell sheet. -/
noncomputable def densityS1 (α κ z : ℝ) : ℝ :=
  if z < 0 then departingAuxInv (departingConstS1 α κ - z * speedS1 α κ / κ)
  else speedS1 α κ / (speedS1 α κ - 1)

/-- Definitional unfolding of `densityS1`. -/
theorem densityS1_def (α κ z : ℝ) :
    densityS1 α κ z =
      if z < 0 then departingAuxInv (departingConstS1 α κ - z * speedS1 α κ / κ)
      else speedS1 α κ / (speedS1 α κ - 1) := by rfl

/-- Polarity profile $A_1(z)$ of the polarisation wave S1 triggered by a departing cell sheet. -/
noncomputable def polarityS1 (α κ z : ℝ) : ℝ :=
  if z < 0 then
    speedS1 α κ * α * (1 - 1 / departingAuxInv (departingConstS1 α κ - z * speedS1 α κ / κ))
  else 1 + (α - 1) * Real.exp (z / (speedS1 α κ - 1))

/-- Definitional unfolding of `polarityS1`. -/
theorem polarityS1_def (α κ z : ℝ) :
    polarityS1 α κ z =
      if z < 0 then
        speedS1 α κ * α * (1 - 1 / departingAuxInv (departingConstS1 α κ - z * speedS1 α κ / κ))
      else 1 + (α - 1) * Real.exp (z / (speedS1 α κ - 1)) := by rfl

@[simp, grind =]
theorem densityS1_of_lt {α κ z : ℝ} (hz : z < 0) :
    densityS1 α κ z = departingAuxInv (departingConstS1 α κ - z * speedS1 α κ / κ) := by
  rw [densityS1_def]; split_ifs; rfl

@[simp, grind =]
theorem densityS1_of_nonneg {α κ z : ℝ} (hz : 0 ≤ z) :
    densityS1 α κ z = speedS1 α κ / (speedS1 α κ - 1) := by
  rw [densityS1_def]; split_ifs with hlt; · linarith
  · rfl

@[simp, grind =]
theorem polarityS1_of_lt {α κ z : ℝ} (hz : z < 0) :
    polarityS1 α κ z =
      speedS1 α κ * α *
        (1 - 1 / departingAuxInv (departingConstS1 α κ - z * speedS1 α κ / κ)) := by
  rw [polarityS1_def]; split_ifs; rfl

@[simp, grind =]
theorem polarityS1_of_nonneg {α κ z : ℝ} (hz : 0 ≤ z) :
    polarityS1 α κ z = 1 + (α - 1) * Real.exp (z / (speedS1 α κ - 1)) := by
  rw [polarityS1_def]; split_ifs with hlt; · linarith
  · rfl

/-- At the threshold interface $z = 0$, $R_1(0) = s_1 / (s_1 - 1)$. -/
theorem densityS1_zero (α κ : ℝ) : densityS1 α κ 0 = speedS1 α κ / (speedS1 α κ - 1) :=
  densityS1_of_nonneg le_rfl

/-- At the threshold interface $z = 0$, $A_1(0) = \alpha$. -/
theorem polarityS1_zero (α κ : ℝ) : polarityS1 α κ 0 = α := by
  rw [polarityS1_of_nonneg le_rfl, zero_div, Real.exp_zero]; ring

section WaveS1Properties

variable {α κ : ℝ}

/-- For $\alpha \in (0, 1)$ and $\kappa > 0$, the S1 wave speed $s_1$ is strictly negative. -/
theorem speedS1_neg (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) : speedS1 α κ < 0 := by
  rw [speedS1_def, neg_lt_zero, Real.sqrt_pos]
  exact mul_pos hκ (sub_pos.mpr ((one_lt_div hα₀).mpr hα₁))

/-- For $\alpha \in (0, 1)$ and $\kappa > 0$, $s_1^2 = \kappa (1 / \alpha - 1)$. -/
theorem speedS1_sq (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    (speedS1 α κ) ^ 2 = κ * (1 / α - 1) := by
  rw [speedS1_def, neg_sq, Real.sq_sqrt (mul_pos hκ (sub_pos.mpr ((one_lt_div hα₀).mpr hα₁))).le]

/-- For $\alpha \in (0, 1)$ and $\kappa > 0$, $s_1 / (s_1 - 1) \in (0, 1)$. -/
theorem speedS1_div_sub_one_mem_Ioo (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    speedS1 α κ / (speedS1 α κ - 1) ∈ Set.Ioo 0 1 := by
  have hs : speedS1 α κ < 0 := speedS1_neg hα₀ hα₁ hκ
  have hs1 : speedS1 α κ - 1 < 0 := by linarith
  exact ⟨div_pos_of_neg_of_neg hs hs1, (div_lt_one_of_neg hs1).mpr (by linarith)⟩

/-- For $\alpha \in (0, 1)$ and $\kappa > 0$, $R_1(z) \in [s_1 / (s_1 - 1), 1]$ for all $z$. -/
theorem densityS1_mem_Icc (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (z : ℝ) :
    densityS1 α κ z ∈ Set.Icc (speedS1 α κ / (speedS1 α κ - 1)) 1 := by
  have hmem := speedS1_div_sub_one_mem_Ioo hα₀ hα₁ hκ
  rcases lt_or_ge z 0 with hz | hz
  · rw [densityS1_of_lt hz]
    have hshift : 0 < z * speedS1 α κ / κ :=
      div_pos (mul_pos_of_neg_of_neg hz (speedS1_neg hα₀ hα₁ hκ)) hκ
    have hanti := strictAnti_departingAuxInv
      (show departingConstS1 α κ - z * speedS1 α κ / κ < departingConstS1 α κ by linarith)
    rw [departingConstS1_def, departingAuxInv_departingAux hmem.1 hmem.2] at hanti
    exact ⟨hanti.le, (departingAuxInv_lt_one _).le⟩
  · rw [densityS1_of_nonneg hz]
    exact ⟨le_rfl, hmem.2.le⟩

/-- For $\alpha \in (0, 1)$ and $\kappa > 0$, $R_1(z) > 0$ for all $z \in \mathbb{R}$. -/
theorem densityS1_pos (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (z : ℝ) :
    0 < densityS1 α κ z :=
  (speedS1_div_sub_one_mem_Ioo hα₀ hα₁ hκ).1.trans_le (densityS1_mem_Icc hα₀ hα₁ hκ z).1

private theorem continuous_if_lt_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h0 : f 0 = g 0) : Continuous (fun z : ℝ ↦ if z < 0 then f z else g z) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · refine hf.continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds hz] with u (hu : u < 0)
    split_ifs; rfl
  · rw [continuousAt_iff_continuous_left_right]
    refine ⟨hf.continuousWithinAt.congr (fun u (hu : u ≤ 0) ↦ ?_) (by simp [h0]),
      hg.continuousWithinAt.congr (fun u (hu : 0 ≤ u) ↦ ?_) (by simp)⟩
    · split_ifs with hlt
      · rfl
      · rw [show u = 0 by linarith, h0]
    · split_ifs with hlt; · linarith
      · rfl
  · refine hg.continuousAt.congr ?_
    filter_upwards [Ioi_mem_nhds hz] with u (hu : 0 < u)
    split_ifs with hlt; · linarith
    · rfl

/-- For $\alpha \in (0, 1)$ and $\kappa > 0$, $R_1$ is globally continuous on $\mathbb{R}$. -/
theorem continuous_densityS1 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    Continuous (densityS1 α κ) := by
  have hmem := speedS1_div_sub_one_mem_Ioo hα₀ hα₁ hκ
  refine continuous_if_lt_zero
    (continuous_departingAuxInv.comp
      (continuous_const.sub ((continuous_id.mul continuous_const).div_const κ)))
    continuous_const ?_
  simp [departingConstS1_def, departingAuxInv_departingAux hmem.1 hmem.2]

private noncomputable def densityS1Left (α κ z : ℝ) : ℝ :=
  departingAuxInv (departingConstS1 α κ - z * speedS1 α κ / κ)

private theorem hasDerivAt_densityS1Left (hκ : κ ≠ 0) (α z : ℝ) :
    HasDerivAt (densityS1Left α κ)
      (speedS1 α κ / κ * (densityS1Left α κ z) ^ 2 * (1 - densityS1Left α κ z)) z := by
  have hinner : HasDerivAt (fun u ↦ departingConstS1 α κ - u * speedS1 α κ / κ)
      (-speedS1 α κ / κ) z := by
    have hmul : HasDerivAt (fun u ↦ u * speedS1 α κ / κ) (speedS1 α κ / κ) z := by
      simpa using ((hasDerivAt_id z).mul_const (speedS1 α κ)).div_const κ
    convert (hasDerivAt_const z (departingConstS1 α κ)).sub hmul using 1; ring
  convert (hasDerivAt_departingAuxInv _).comp z hinner using 1
  · rfl
  · have := hκ; simp only [densityS1Left]; ring

/-- On $(-\infty, 0)$, $R_1'(z) = (s_1 / \kappa) R_1(z)^2 (1 - R_1(z))$. -/
theorem hasDerivAt_densityS1_of_lt (hκ : 0 < κ) {z : ℝ} (hz : z < 0) :
    HasDerivAt (densityS1 α κ)
      (speedS1 α κ / κ * (densityS1 α κ z) ^ 2 * (1 - densityS1 α κ z)) z := by
  have hev : densityS1 α κ =ᶠ[𝓝 z] densityS1Left α κ := by
    filter_upwards [Iio_mem_nhds hz] with u hu; exact densityS1_of_lt hu
  simpa [densityS1Left, densityS1_of_lt hz] using
    (hasDerivAt_densityS1Left hκ.ne' α z).congr_of_eventuallyEq hev

/-- On $(0, \infty)$, $R_1'(z) = 0$. -/
theorem hasDerivAt_densityS1_of_gt {z : ℝ} (hz : 0 < z) :
    HasDerivAt (densityS1 α κ) 0 z := by
  have hev : densityS1 α κ =ᶠ[𝓝 z] fun _ ↦ speedS1 α κ / (speedS1 α κ - 1) := by
    filter_upwards [Ioi_mem_nhds hz] with u (hu : 0 < u); exact densityS1_of_nonneg hu.le
  exact (hasDerivAt_const z _).congr_of_eventuallyEq hev

private theorem hasDerivAt_polarityS1Left (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (z : ℝ) :
    HasDerivAt (fun u ↦ speedS1 α κ * α * (1 - 1 / densityS1Left α κ u))
      ((1 - α) * (1 - densityS1Left α κ z)) z := by
  have hy_ne : densityS1Left α κ z ≠ 0 := (departingAuxInv_pos _).ne'
  have hd := hasDerivAt_waveVelocity (s := speedS1 α κ * α) hy_ne
    (hasDerivAt_densityS1Left hκ.ne' α z)
  convert hd using 1
  · rfl
  · have hsq : (speedS1 α κ) ^ 2 = κ * (1 / α - 1) := speedS1_sq hα₀ hα₁ hκ
    have hα_ne : α ≠ 0 := hα₀.ne'
    have hκ_ne : κ ≠ 0 := hκ.ne'
    calc
      (1 - α) * (1 - densityS1Left α κ z)
        = κ * (1 / α - 1) * α / κ * (1 - densityS1Left α κ z) := by field_simp
      _ = (speedS1 α κ) ^ 2 * α / κ * (1 - densityS1Left α κ z) := by rw [hsq]
      _ = speedS1 α κ * α *
            (speedS1 α κ / κ * (densityS1Left α κ z) ^ 2 * (1 - densityS1Left α κ z)) /
            (densityS1Left α κ z) ^ 2 := by field_simp

private theorem hasDerivAt_polarityS1Right (α κ z : ℝ) :
    HasDerivAt (fun u ↦ 1 + (α - 1) * Real.exp (u / (speedS1 α κ - 1)))
      ((α - 1) / (speedS1 α κ - 1) * Real.exp (z / (speedS1 α κ - 1))) z := by
  have hlin : HasDerivAt (fun u ↦ u / (speedS1 α κ - 1)) (1 / (speedS1 α κ - 1)) z := by
    simpa [one_div] using (hasDerivAt_id z).div_const (speedS1 α κ - 1)
  have hexp : HasDerivAt (fun u ↦ (α - 1) * Real.exp (u / (speedS1 α κ - 1)))
      ((α - 1) / (speedS1 α κ - 1) * Real.exp (z / (speedS1 α κ - 1))) z := by
    convert ((Real.hasDerivAt_exp _).comp z hlin).const_mul (α - 1) using 1
    · rfl
    · ring
  simpa using hexp.const_add 1

/-- On $(-\infty, 0)$, $A_1'(z) = (1 - \alpha) (1 - R_1(z))$. -/
theorem hasDerivAt_polarityS1_of_lt (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) {z : ℝ}
    (hz : z < 0) :
    HasDerivAt (polarityS1 α κ) ((1 - α) * (1 - densityS1 α κ z)) z := by
  have hev : polarityS1 α κ =ᶠ[𝓝 z]
      fun u ↦ speedS1 α κ * α * (1 - 1 / densityS1Left α κ u) := by
    filter_upwards [Iio_mem_nhds hz] with u hu; exact polarityS1_of_lt hu
  simpa [densityS1Left, densityS1_of_lt hz] using
    (hasDerivAt_polarityS1Left hα₀ hα₁ hκ z).congr_of_eventuallyEq hev

/-- On $(0, \infty)$, $A_1'(z) = ((\alpha - 1) / (s_1 - 1)) \exp(z / (s_1 - 1))$. -/
theorem hasDerivAt_polarityS1_of_gt {z : ℝ} (hz : 0 < z) :
    HasDerivAt (polarityS1 α κ)
      ((α - 1) / (speedS1 α κ - 1) * Real.exp (z / (speedS1 α κ - 1))) z := by
  have hev : polarityS1 α κ =ᶠ[𝓝 z]
      fun u ↦ 1 + (α - 1) * Real.exp (u / (speedS1 α κ - 1)) := by
    filter_upwards [Ioi_mem_nhds hz] with u (hu : 0 < u); exact polarityS1_of_nonneg hu.le
  exact (hasDerivAt_polarityS1Right α κ z).congr_of_eventuallyEq hev

/-- Two-sided differentiability of $A_1$ at $z = 0$ with $A_1'(0) = (\alpha - 1) / (s_1 - 1)$. -/
theorem hasDerivAt_polarityS1_zero (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    HasDerivAt (polarityS1 α κ) ((α - 1) / (speedS1 α κ - 1)) 0 := by
  have hmem := speedS1_div_sub_one_mem_Ioo hα₀ hα₁ hκ
  have hs : speedS1 α κ < 0 := speedS1_neg hα₀ hα₁ hκ
  have hs_ne : speedS1 α κ ≠ 0 := hs.ne
  have hs1_ne : speedS1 α κ - 1 ≠ 0 := by linarith
  have hy0_eq : densityS1Left α κ 0 = speedS1 α κ / (speedS1 α κ - 1) := by
    simp [densityS1Left, departingConstS1_def, departingAuxInv_departingAux hmem.1 hmem.2]
  have hfL0 : speedS1 α κ * α * (1 - 1 / densityS1Left α κ 0) = α := by
    rw [hy0_eq]; field_simp; ring
  have hdL0 : (1 - α) * (1 - densityS1Left α κ 0) = (α - 1) / (speedS1 α κ - 1) := by
    rw [hy0_eq]; field_simp; ring
  have hleft : HasDerivWithinAt (polarityS1 α κ) ((α - 1) / (speedS1 α κ - 1)) (Set.Iic 0) 0 := by
    have h0 := (hasDerivAt_polarityS1Left hα₀ hα₁ hκ 0).hasDerivWithinAt (s := Set.Iic 0)
    rw [hdL0] at h0
    refine h0.congr (fun u (hu : u ≤ 0) ↦ ?_) (by rw [polarityS1_zero, hfL0])
    rcases lt_or_eq_of_le hu with hlt | rfl
    · exact polarityS1_of_lt hlt
    · rw [polarityS1_zero, hfL0]
  have hright : HasDerivWithinAt (polarityS1 α κ) ((α - 1) / (speedS1 α κ - 1)) (Set.Ici 0) 0 := by
    have h0 := (hasDerivAt_polarityS1Right α κ 0).hasDerivWithinAt (s := Set.Ici 0)
    simp only [zero_div, Real.exp_zero, mul_one] at h0
    exact h0.congr (fun u (hu : 0 ≤ u) ↦ polarityS1_of_nonneg hu) (polarityS1_of_nonneg le_rfl)
  have hunion := hleft.union hright
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion

/-- At $z = 0$, $A_1'(0) = (\alpha - 1) / (s_1 - 1)$. -/
theorem deriv_polarityS1_zero (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    deriv (polarityS1 α κ) 0 = (α - 1) / (speedS1 α κ - 1) :=
  (hasDerivAt_polarityS1_zero hα₀ hα₁ hκ).deriv

/-- Explicit formula for `deriv (polarityS1 α κ)` across all $z \in \mathbb{R}$. -/
theorem deriv_polarityS1 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (z : ℝ) :
    deriv (polarityS1 α κ) z =
      if z < 0 then (1 - α) * (1 - densityS1 α κ z)
      else (α - 1) / (speedS1 α κ - 1) * Real.exp (z / (speedS1 α κ - 1)) := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · simp [hz, (hasDerivAt_polarityS1_of_lt hα₀ hα₁ hκ hz).deriv]
  · simp [deriv_polarityS1_zero hα₀ hα₁ hκ]
  · simp [not_lt.mpr hz.le, (hasDerivAt_polarityS1_of_gt hz).deriv]

/-- For $\alpha \in (0, 1)$ and $\kappa > 0$, $A_1$ is globally $C^1$ on $\mathbb{R}$. -/
theorem contDiff_one_polarityS1 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    ContDiff ℝ 1 (polarityS1 α κ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z ↦ ?_, ?_⟩
  · rcases lt_trichotomy z 0 with hz | rfl | hz
    · exact (hasDerivAt_polarityS1_of_lt hα₀ hα₁ hκ hz).differentiableAt
    · exact (hasDerivAt_polarityS1_zero hα₀ hα₁ hκ).differentiableAt
    · exact (hasDerivAt_polarityS1_of_gt hz).differentiableAt
  · rw [funext (deriv_polarityS1 hα₀ hα₁ hκ)]
    refine continuous_if_lt_zero
      (continuous_const.mul (continuous_const.sub (continuous_densityS1 hα₀ hα₁ hκ)))
      (continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const _))) ?_
    have hs1_ne : speedS1 α κ - 1 ≠ 0 := by linarith [speedS1_neg hα₀ hα₁ hκ]
    rw [densityS1_zero, zero_div, Real.exp_zero, mul_one]; field_simp; ring

/-- For $\alpha \in (0, 1)$ and $\kappa > 0$, $A_1'(z) > 0$ for every $z \in \mathbb{R}$. -/
theorem deriv_polarityS1_pos (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (z : ℝ) :
    0 < deriv (polarityS1 α κ) z := by
  rw [deriv_polarityS1 hα₀ hα₁ hκ z]
  split_ifs with hz
  · rw [densityS1_of_lt hz]
    exact mul_pos (sub_pos.mpr hα₁) (sub_pos.mpr (departingAuxInv_lt_one _))
  · have hs : speedS1 α κ < 0 := speedS1_neg hα₀ hα₁ hκ
    exact mul_pos (div_pos_of_neg_of_neg (by linarith) (by linarith)) (Real.exp_pos _)

/-- For $\alpha \in (0, 1)$ and $\kappa > 0$, $A_1$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_polarityS1 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    StrictMono (polarityS1 α κ) :=
  strictMono_of_deriv_pos (deriv_polarityS1_pos hα₀ hα₁ hκ)

/-- Threshold crossing characterization: $A_1(z) < \alpha \iff z < 0$. -/
theorem polarityS1_lt_alpha_iff (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) {z : ℝ} :
    polarityS1 α κ z < α ↔ z < 0 := by
  nth_rw 2 [← polarityS1_zero α κ]
  exact (strictMono_polarityS1 hα₀ hα₁ hκ).lt_iff_lt

/-- Threshold crossing characterization: $A_1(z) \le \alpha \iff z \le 0$. -/
theorem polarityS1_le_alpha_iff (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) {z : ℝ} :
    polarityS1 α κ z ≤ α ↔ z ≤ 0 := by
  nth_rw 2 [← polarityS1_zero α κ]
  exact (strictMono_polarityS1 hα₀ hα₁ hκ).le_iff_le

/-- Upstream rest-density limit: $R_1(z) \to 1$ as $z \to -\infty$. -/
theorem tendsto_densityS1_atBot (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    Tendsto (densityS1 α κ) atBot (𝓝 1) := by
  have hs : speedS1 α κ < 0 := speedS1_neg hα₀ hα₁ hκ
  have harg : Tendsto (fun z ↦ departingConstS1 α κ - z * speedS1 α κ / κ) atBot atBot := by
    have h1 : Tendsto (fun z ↦ z * (speedS1 α κ / κ)) atBot atTop :=
      tendsto_id.atBot_mul_const_of_neg (div_neg_of_neg_of_pos hs hκ)
    refine (tendsto_atBot_add_const_left atBot (departingConstS1 α κ)
      (tendsto_neg_atTop_atBot.comp h1)).congr fun z ↦ by simp only [Function.comp_apply]; ring
  refine (tendsto_departingAuxInv_atBot.comp harg).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
  exact (densityS1_of_lt hz).symm

/-- Upstream rest-polarity limit: $A_1(z) \to 0$ as $z \to -\infty$. -/
theorem tendsto_polarityS1_atBot (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    Tendsto (polarityS1 α κ) atBot (𝓝 0) := by
  have hR := tendsto_densityS1_atBot hα₀ hα₁ hκ
  have hinv : Tendsto (fun z ↦ 1 / densityS1 α κ z) atBot (𝓝 1) := by
    simpa [one_div] using hR.inv₀ one_ne_zero
  have hsub : Tendsto (fun z ↦ 1 - 1 / densityS1 α κ z) atBot (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hlim : Tendsto (fun z ↦ speedS1 α κ * α * (1 - 1 / densityS1 α κ z)) atBot (𝓝 0) := by
    simpa using hsub.const_mul (speedS1 α κ * α)
  refine hlim.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
  rw [polarityS1_of_lt hz, densityS1_of_lt hz]

/-- Downstream migrating-density limit: $R_1(z) \to s_1 / (s_1 - 1)$ as $z \to +\infty$. -/
theorem tendsto_densityS1_atTop :
    Tendsto (densityS1 α κ) atTop (𝓝 (speedS1 α κ / (speedS1 α κ - 1))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
  exact (densityS1_of_nonneg hz).symm

/-- Downstream migrating-polarity limit: $A_1(z) \to 1$ as $z \to +\infty$. -/
theorem tendsto_polarityS1_atTop (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    Tendsto (polarityS1 α κ) atTop (𝓝 1) := by
  have hs1 : speedS1 α κ - 1 < 0 := by linarith [speedS1_neg hα₀ hα₁ hκ]
  have hlin : Tendsto (fun z ↦ z * (1 / (speedS1 α κ - 1))) atTop atBot :=
    tendsto_id.atTop_mul_const_of_neg (one_div_neg.mpr hs1)
  have hexp : Tendsto (fun z ↦ 1 + (α - 1) * Real.exp (z / (speedS1 α κ - 1))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun z ↦ (α - 1) * Real.exp (z / (speedS1 α κ - 1))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (Real.tendsto_exp_atBot.comp hlin).const_mul (α - 1)
    simpa using h0.const_add 1
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
  exact (polarityS1_of_nonneg hz).symm

/-- On $(-\infty, 0)$, $(R_1, A_1)$ solves the travelling wave ODE system at speed $s_1$. -/
theorem isTravellingWaveODESolutionOn_Iio_S1 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    IsTravellingWaveODESolutionOn α κ (speedS1 α κ) (Set.Iio 0) (densityS1 α κ)
      (polarityS1 α κ) := by
  intro z (hz : z < 0)
  have hle : polarityS1 α κ z ≤ α := (polarityS1_le_alpha_iff hα₀ hα₁ hκ).mpr hz.le
  have hRpos : 0 < densityS1 α κ z := densityS1_pos hα₀ hα₁ hκ z
  have hRne : densityS1 α κ z ≠ 0 := hRpos.ne'
  have hs_ne : speedS1 α κ ≠ 0 := (speedS1_neg hα₀ hα₁ hκ).ne
  refine ⟨hRpos, ?_, ?_⟩
  · convert hasDerivAt_densityS1_of_lt hκ hz using 1
    rw [travWaveDensityRHS_of_le hle]; ring
  · convert hasDerivAt_polarityS1_of_lt hα₀ hα₁ hκ hz using 1
    rw [travWavePolarityRHS_def, polarityS1_of_lt hz, ← densityS1_of_lt hz]; field_simp; ring

/-- On $(0, \infty)$, $(R_1, A_1)$ solves the travelling wave ODE system at speed $s_1$. -/
theorem isTravellingWaveODESolutionOn_Ioi_S1 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    IsTravellingWaveODESolutionOn α κ (speedS1 α κ) (Set.Ioi 0) (densityS1 α κ)
      (polarityS1 α κ) := by
  intro z (hz : 0 < z)
  have hgt : α < polarityS1 α κ z :=
    not_le.mp (mt (polarityS1_le_alpha_iff hα₀ hα₁ hκ).mp (not_le.mpr hz))
  have hs : speedS1 α κ < 0 := speedS1_neg hα₀ hα₁ hκ
  have hs_ne : speedS1 α κ ≠ 0 := hs.ne
  have hs1_ne : speedS1 α κ - 1 ≠ 0 := by linarith
  refine ⟨densityS1_pos hα₀ hα₁ hκ z, ?_, ?_⟩
  · convert hasDerivAt_densityS1_of_gt (α := α) (κ := κ) hz using 1
    rw [travWaveDensityRHS_of_gt hgt, densityS1_of_nonneg hz.le]; field_simp; ring
  · convert hasDerivAt_polarityS1_of_gt (α := α) (κ := κ) hz using 1
    rw [travWavePolarityRHS_def, densityS1_of_nonneg hz.le, polarityS1_of_nonneg hz.le]
    field_simp; ring

/-- Away from $z = 0$, $(R_1, A_1)$ solves the travelling wave ODE system at speed $s_1$. -/
theorem isTravellingWaveODESolutionOn_ne_zero_S1 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    IsTravellingWaveODESolutionOn α κ (speedS1 α κ) {z : ℝ | z ≠ 0} (densityS1 α κ)
      (polarityS1 α κ) := by
  rw [show ({z : ℝ | z ≠ 0} : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 by ext z; exact ne_iff_lt_or_gt]
  exact isTravellingWaveODESolutionOn_union (isTravellingWaveODESolutionOn_Iio_S1 hα₀ hα₁ hκ)
    (isTravellingWaveODESolutionOn_Ioi_S1 hα₀ hα₁ hκ)

/-- Away from $x - s_1 t = 0$, the S1 travelling wave $\rho(x, t) = R_1(x - s_1 t)$,
$a(x, t) = A_1(x - s_1 t)$ solves the 1D continuum PDE system. -/
theorem isContinuumPDESolutionOn_S1 (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    IsContinuumPDESolutionOn α κ {p : ℝ × ℝ | p.1 - speedS1 α κ * p.2 ≠ 0}
      (fun x t ↦ densityS1 α κ (x - speedS1 α κ * t))
      (fun x t ↦ polarityS1 α κ (x - speedS1 α κ * t)) :=
  isContinuumPDESolutionOn_of_travellingWave isOpen_ne hκ.ne' (speedS1_neg hα₀ hα₁ hκ).ne
    (isTravellingWaveODESolutionOn_ne_zero_S1 hα₀ hα₁ hκ)

/-- Exact exponential asymptotics of $1 - R_1(z)$ as $z \to -\infty$:
$\exp(s_1 z / \kappa) (1 - R_1(z)) \to \exp(M - 1)$. -/
theorem tendsto_exp_mul_one_sub_densityS1_atBot (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    Tendsto (fun z ↦ Real.exp (speedS1 α κ * z / κ) * (1 - densityS1 α κ z)) atBot
      (𝓝 (Real.exp (departingConstS1 α κ - 1))) := by
  have hR := tendsto_densityS1_atBot hα₀ hα₁ hκ
  have hrhs : Tendsto (fun z ↦ densityS1 α κ z *
      Real.exp (departingConstS1 α κ - 1 / densityS1 α κ z)) atBot
      (𝓝 (Real.exp (departingConstS1 α κ - 1))) := by
    have hinv : Tendsto (fun z ↦ 1 / densityS1 α κ z) atBot (𝓝 1) := by
      simpa [one_div] using hR.inv₀ one_ne_zero
    have hexp : Tendsto (fun z ↦ Real.exp (departingConstS1 α κ - 1 / densityS1 α κ z)) atBot
        (𝓝 (Real.exp (departingConstS1 α κ - 1))) :=
      Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := departingConstS1 α κ)).sub hinv)
    simpa using hR.mul hexp
  refine hrhs.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
  have hRz := densityS1_of_lt (α := α) (κ := κ) hz
  have hy0 : 0 < densityS1 α κ z := by rw [hRz]; exact departingAuxInv_pos _
  have hy1 : densityS1 α κ z < 1 := by rw [hRz]; exact departingAuxInv_lt_one _
  have hg : departingAux (densityS1 α κ z) = departingConstS1 α κ - z * speedS1 α κ / κ := by
    rw [hRz, departingAux_departingAuxInv]
  rw [departingAux_def] at hg
  have hlog : Real.log (1 / densityS1 α κ z - 1) =
      departingConstS1 α κ - 1 / densityS1 α κ z - speedS1 α κ * z / κ := by
    have hcomm : z * speedS1 α κ / κ = speedS1 α κ * z / κ := by ring
    linarith
  have hpos : 0 < 1 / densityS1 α κ z - 1 := sub_pos.mpr ((one_lt_div hy0).mpr hy1)
  have hexp_eq := congrArg Real.exp hlog
  rw [Real.exp_log hpos, sub_eq_add_neg (departingConstS1 α κ - 1 / densityS1 α κ z),
    Real.exp_add] at hexp_eq
  have hy_ne : densityS1 α κ z ≠ 0 := hy0.ne'
  have h1 : 1 - densityS1 α κ z =
      densityS1 α κ z * Real.exp (departingConstS1 α κ - 1 / densityS1 α κ z) *
        Real.exp (-(speedS1 α κ * z / κ)) := by
    have hdiv : 1 / densityS1 α κ z - 1 = (1 - densityS1 α κ z) / densityS1 α κ z := by
      field_simp
    rw [hdiv, div_eq_iff hy_ne] at hexp_eq
    linarith
  calc
    densityS1 α κ z * Real.exp (departingConstS1 α κ - 1 / densityS1 α κ z)
      = Real.exp (speedS1 α κ * z / κ) * Real.exp (-(speedS1 α κ * z / κ)) *
          (densityS1 α κ z * Real.exp (departingConstS1 α κ - 1 / densityS1 α κ z)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (speedS1 α κ * z / κ) * (1 - densityS1 α κ z) := by rw [h1]; ring

/-- Exact exponential decay rate of $R_1'(z)$ as $z \to -\infty$:
$\exp(s_1 z / \kappa) R_1'(z) \to (s_1 / \kappa) \exp(M - 1) \ne 0$. -/
theorem tendsto_exp_mul_deriv_densityS1_atBot (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    Tendsto (fun z ↦ Real.exp (speedS1 α κ * z / κ) * deriv (densityS1 α κ) z) atBot
      (𝓝 (speedS1 α κ / κ * Real.exp (departingConstS1 α κ - 1))) := by
  have hR := tendsto_densityS1_atBot hα₀ hα₁ hκ
  have hexp := tendsto_exp_mul_one_sub_densityS1_atBot hα₀ hα₁ hκ
  have hprod : Tendsto (fun z ↦ (speedS1 α κ / κ * (densityS1 α κ z) ^ 2) *
      (Real.exp (speedS1 α κ * z / κ) * (1 - densityS1 α κ z))) atBot
      (𝓝 (speedS1 α κ / κ * Real.exp (departingConstS1 α κ - 1))) := by
    simpa using ((hR.pow 2).const_mul (speedS1 α κ / κ)).mul hexp
  refine hprod.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
  rw [(hasDerivAt_densityS1_of_lt hκ hz).deriv]; ring

/-- Exact exponential decay rate of $A_1'(z)$ as $z \to -\infty$:
$\exp(s_1 z / \kappa) A_1'(z) \to (1 - \alpha) \exp(M - 1) > 0$. -/
theorem tendsto_exp_mul_deriv_polarityS1_atBot (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    Tendsto (fun z ↦ Real.exp (speedS1 α κ * z / κ) * deriv (polarityS1 α κ) z) atBot
      (𝓝 ((1 - α) * Real.exp (departingConstS1 α κ - 1))) := by
  refine ((tendsto_exp_mul_one_sub_densityS1_atBot hα₀ hα₁ hκ).const_mul (1 - α)).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
  rw [(hasDerivAt_polarityS1_of_lt hα₀ hα₁ hκ hz).deriv]; ring

private theorem tendsto_abs_exp_three_mul_atBot_of_tendsto (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) {F : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hF : Tendsto (fun z ↦ Real.exp (speedS1 α κ * z / κ) * F z) atBot (𝓝 L)) :
    Tendsto (fun z ↦ |Real.exp (3 * speedS1 α κ * z / κ) * F z|) atBot atTop := by
  have hs : speedS1 α κ < 0 := speedS1_neg hα₀ hα₁ hκ
  have h2exp : Tendsto (fun z ↦ Real.exp (2 * speedS1 α κ * z / κ)) atBot atTop := by
    have hlin : Tendsto (fun z ↦ z * (2 * speedS1 α κ / κ)) atBot atTop :=
      tendsto_id.atBot_mul_const_of_neg (div_neg_of_neg_of_pos (by linarith) hκ)
    exact (Real.tendsto_exp_atTop.comp hlin).congr fun z ↦ congrArg Real.exp (by ring)
  refine (h2exp.atTop_mul_pos (abs_pos.mpr hL) hF.abs).congr fun z ↦ ?_
  have hsplit : 3 * speedS1 α κ * z / κ =
      2 * speedS1 α κ * z / κ + speedS1 α κ * z / κ := by ring
  simp only [hsplit, Real.exp_add, abs_mul, abs_of_pos (Real.exp_pos _)]
  ring

/-- Because $R_1'(z)$ decays at the exact rate $\exp(-s_1 z / \kappa)$ rather than
$\exp(-3 s_1 z / \kappa)$, $|\exp(3 s_1 z / \kappa) R_1'(z)| \to +\infty$ as $z \to -\infty$. -/
theorem tendsto_abs_exp_three_mul_deriv_densityS1_atBot (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) :
    Tendsto (fun z ↦ |Real.exp (3 * speedS1 α κ * z / κ) * deriv (densityS1 α κ) z|)
      atBot atTop :=
  tendsto_abs_exp_three_mul_atBot_of_tendsto hα₀ hα₁ hκ
    (mul_ne_zero (div_neg_of_neg_of_pos (speedS1_neg hα₀ hα₁ hκ) hκ).ne (Real.exp_pos _).ne')
    (tendsto_exp_mul_deriv_densityS1_atBot hα₀ hα₁ hκ)

/-- Likewise, $|\exp(3 s_1 z / \kappa) A_1'(z)| \to +\infty$ as $z \to -\infty$. -/
theorem tendsto_abs_exp_three_mul_deriv_polarityS1_atBot (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) :
    Tendsto (fun z ↦ |Real.exp (3 * speedS1 α κ * z / κ) * deriv (polarityS1 α κ) z|)
      atBot atTop :=
  tendsto_abs_exp_three_mul_atBot_of_tendsto hα₀ hα₁ hκ
    (mul_pos (sub_pos.mpr hα₁) (Real.exp_pos _)).ne'
    (tendsto_exp_mul_deriv_polarityS1_atBot hα₀ hα₁ hκ)

end WaveS1Properties

/-- Concrete parameter evaluation: for $\alpha = 1 / 5 \in (0, 1)$ and $\kappa = 1 > 0$, the S1
wave speed is $s_1 = -2$. -/
theorem speedS1_one_fifth_one : speedS1 (1 / 5) 1 = -2 := by
  rw [speedS1_def, show (1 : ℝ) * (1 / (1 / 5) - 1) = (2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Concrete specialization at $\alpha = 1 / 5, \kappa = 1$ ($s_1 = -2$):
$|\exp(-6 z) R_1'(z)| \to +\infty$ as $z \to -\infty$. -/
theorem tendsto_abs_exp_six_mul_deriv_densityS1_one_fifth_atBot :
    Tendsto (fun z ↦ |Real.exp (-6 * z) * deriv (densityS1 (1 / 5) 1) z|) atBot atTop := by
  refine (tendsto_abs_exp_three_mul_deriv_densityS1_atBot
    (α := 1 / 5) (κ := 1) (by norm_num) (by norm_num) (by norm_num)).congr fun z ↦ ?_
  rw [speedS1_one_fifth_one]
  exact congrArg (fun u ↦ |Real.exp u * deriv (densityS1 (1 / 5) 1) z|) (by ring)

/-- Concrete refutation of the $\exp(-3 s_1 z / \kappa)$ decay bound at $\alpha = 1 / 5 \in (0, 1)$
and $\kappa = 1 > 0$: there is no constant $C \in \mathbb{R}$ bounding $|R_1'(z)| \le C
\exp(-3 s_1 z / \kappa)$ eventually as $z \to -\infty$. -/
theorem not_eventually_deriv_densityS1_le_exp_neg_three_speedS1 :
    ¬ ∃ C : ℝ, ∀ᶠ z in atBot,
      |deriv (densityS1 (1 / 5) 1) z| ≤
        C * Real.exp (-3 * speedS1 (1 / 5) 1 * z / 1) := by
  rintro ⟨C, hC⟩
  have htop := (tendsto_abs_exp_three_mul_deriv_densityS1_atBot
    (α := 1 / 5) (κ := 1) (by norm_num) (by norm_num) (by norm_num)).eventually_gt_atTop
    (max C 0 + 1)
  obtain ⟨z, hgt, hle⟩ := (htop.and hC).exists
  have hexp_pos : 0 < Real.exp (3 * speedS1 (1 / 5) 1 * z / 1) := Real.exp_pos _
  have hmul : Real.exp (3 * speedS1 (1 / 5) 1 * z / 1) * |deriv (densityS1 (1 / 5) 1) z| ≤ C := by
    have h1 := mul_le_mul_of_nonneg_left hle hexp_pos.le
    have hcancel : Real.exp (3 * speedS1 (1 / 5) 1 * z / 1) *
        (C * Real.exp (-3 * speedS1 (1 / 5) 1 * z / 1)) = C := by
      calc
        Real.exp (3 * speedS1 (1 / 5) 1 * z / 1) *
            (C * Real.exp (-3 * speedS1 (1 / 5) 1 * z / 1))
          = C * (Real.exp (3 * speedS1 (1 / 5) 1 * z / 1) *
              Real.exp (-(3 * speedS1 (1 / 5) 1 * z / 1))) := by
              rw [show -3 * speedS1 (1 / 5) 1 * z / 1 = -(3 * speedS1 (1 / 5) 1 * z / 1) by ring]
              ring
        _ = C := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  rw [abs_mul, abs_of_pos hexp_pos] at hgt
  linarith [le_max_left C 0]

end Papers.arxiv_2103_00756

end

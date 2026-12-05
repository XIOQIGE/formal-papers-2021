module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: My A. Vu, Nam H. Nguyen, Hanh Le T. Nguyen,
   Anh N. Ta, Mong H. Nguyen, "Optimal fire allocation in a combat model of mixed NCW type",
   arXiv:2104.02983, https://arxiv.org/abs/2104.02983. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.ContinuousOn

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for the Mixed NCW Lanchester Combat Model (`arXiv:2104.02983`)

Core structures, canonical `2`-simplex fire allocations (`Convexity.StdSimplex ℝ (Fin 3)`),
attrition rates, threatening rates, optimal allocation rule, ODE trajectory predicates, and
closed-form pure-strategy trajectories from `BvsARN.tex`
(Sections 2.1–2.2).
-/

@[expose] public section

namespace Papers.arxiv_2104_02983

/-- Parameters and initial troop strengths for a mixed Network-Centric Warfare Lanchester
engagement between Blue force `B` and Red forces `(R, N, A)`. -/
@[ext]
structure CombatEngagement where
  /-- Attrition rate of Blue force `B` against Red armed force `R`. -/
  betaR : ℝ
  /-- Attrition rate of Blue force `B` against independent Red force `A`. -/
  betaA : ℝ
  /-- Attrition rate of Blue force `B` against Red supply unit `N`. -/
  betaN : ℝ
  /-- Fully-connected attrition rate of Red armed force `R` against Blue force `B`. -/
  alphaC : ℝ
  /-- Disconnected attrition rate of Red armed force `R` against Blue force `B`. -/
  alphaD : ℝ
  /-- Attrition rate of independent Red force `A` against Blue force `B`. -/
  gammaA : ℝ
  /-- Initial troop strength of Blue force `B`. -/
  B0 : ℝ
  /-- Initial troop strength of Red armed force `R`. -/
  R0 : ℝ
  /-- Initial troop strength of Red supply unit `N`. -/
  N0 : ℝ
  /-- Initial troop strength of independent Red force `A`. -/
  A0 : ℝ

/-- Pure fire allocation concentrating all Blue firepower on the Red armed force `R`. -/
def allocR : Fin 3 → ℝ := ![1, 0, 0]

/-- Pure fire allocation concentrating all Blue firepower on the Red supply unit `N`. -/
def allocN : Fin 3 → ℝ := ![0, 1, 0]

/-- Pure fire allocation concentrating all Blue firepower on the independent Red force `A`. -/
def allocA : Fin 3 → ℝ := ![0, 0, 1]

@[simp] theorem allocR_zero : allocR 0 = 1 := rfl
@[simp] theorem allocR_one : allocR 1 = 0 := rfl
@[simp] theorem allocR_two : allocR 2 = 0 := rfl
@[simp] theorem allocN_zero : allocN 0 = 0 := rfl
@[simp] theorem allocN_one : allocN 1 = 1 := rfl
@[simp] theorem allocN_two : allocN 2 = 0 := rfl
@[simp] theorem allocA_zero : allocA 0 = 0 := rfl
@[simp] theorem allocA_one : allocA 1 = 0 := rfl
@[simp] theorem allocA_two : allocA 2 = 1 := rfl

/-- The canonical `2`-simplex image of `Convexity.StdSimplex ℝ (Fin 3)` consisting of admissible
constant fire allocations `\pi : \mathrm{Fin}\, 3 \to \mathbb{R}` with entries in `[0, 1]`
summing to `1`. -/
abbrev admissibleAllocations : Set (Fin 3 → ℝ) :=
  Set.range (fun t : Convexity.StdSimplex ℝ (Fin 3) ↦ (t.weights : Fin 3 → ℝ))

/-- Nonnegativity and unit-sum characterization for `admissibleAllocations`. -/
theorem mem_admissibleAllocations_iff_nonneg {π : Fin 3 → ℝ} :
    π ∈ admissibleAllocations ↔ (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 := by
  rw [admissibleAllocations, Convexity.StdSimplex.range_toFun_comp_weights]
  simp [Set.mem_iInter]

/-- Coordinatewise `[0, 1]` and unit-sum characterization for `admissibleAllocations`. -/
@[grind =]
theorem mem_admissibleAllocations_iff {π : Fin 3 → ℝ} :
    π ∈ admissibleAllocations ↔ (∀ i, π i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, π i = 1 := by
  rw [mem_admissibleAllocations_iff_nonneg]
  refine ⟨fun ⟨h0, hsum⟩ ↦ ⟨fun i ↦ ⟨h0 i, ?_⟩, hsum⟩, fun ⟨h01, hsum⟩ ↦ ⟨fun i ↦ (h01 i).1, hsum⟩⟩
  calc
    π i ≤ ∑ j : Fin 3, π j := Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)
    _ = 1 := hsum

/-- Linear attrition function modeling how the supply unit `N` modulates the attrition rate of `R`
against `B`, interpolating between `\alpha_d` at `N = 0` and `\alpha_c` at `N = N_0`. -/
noncomputable def attritionFunc (αd αc N₀ N : ℝ) : ℝ :=
  αd + (αc - αd) * (N / N₀)

theorem attritionFunc_def (αd αc N₀ N : ℝ) :
    attritionFunc αd αc N₀ N = αd + (αc - αd) * (N / N₀) := rfl

@[simp]
theorem attritionFunc_self (αd αc : ℝ) {N₀ : ℝ} (hN₀ : N₀ ≠ 0) :
    attritionFunc αd αc N₀ N₀ = αc := by
  simp [attritionFunc_def, div_self hN₀]

@[simp]
theorem attritionFunc_zero (αd αc N₀ : ℝ) :
    attritionFunc αd αc N₀ 0 = αd := by
  simp [attritionFunc_def]

/-- Threatening rate `b_1 = \alpha_c \beta_R` of the Red armed force `R`. -/
def threatRateR (αc βR : ℝ) : ℝ := αc * βR

/-- Threatening rate `b_2 = \beta_N (\alpha_c - \alpha_d) R_0 / N_0` of the supply unit `N`. -/
noncomputable def threatRateN (αd αc βN R₀ N₀ : ℝ) : ℝ := βN * (αc - αd) * R₀ / N₀

/-- Threatening rate `b_3 = \gamma_A \beta_A` of the independent Red force `A`. -/
def threatRateA (γA βA : ℝ) : ℝ := γA * βA

/-- Triple of threatening rates `(b_1, b_2, b_3)` for `(R, N, A)`. -/
noncomputable def threatRates (αd αc βR βN βA γA R₀ N₀ : ℝ) : Fin 3 → ℝ :=
  ![threatRateR αc βR, threatRateN αd αc βN R₀ N₀, threatRateA γA βA]

theorem threatRateR_def (αc βR : ℝ) : threatRateR αc βR = αc * βR := rfl
theorem threatRateN_def (αd αc βN R₀ N₀ : ℝ) :
    threatRateN αd αc βN R₀ N₀ = βN * (αc - αd) * R₀ / N₀ := rfl
theorem threatRateA_def (γA βA : ℝ) : threatRateA γA βA = γA * βA := rfl

@[simp] theorem threatRates_zero (αd αc βR βN βA γA R₀ N₀ : ℝ) :
    threatRates αd αc βR βN βA γA R₀ N₀ 0 = threatRateR αc βR := rfl
@[simp] theorem threatRates_one (αd αc βR βN βA γA R₀ N₀ : ℝ) :
    threatRates αd αc βR βN βA γA R₀ N₀ 1 = threatRateN αd αc βN R₀ N₀ := rfl
@[simp] theorem threatRates_two (αd αc βR βN βA γA R₀ N₀ : ℝ) :
    threatRates αd αc βR βN βA γA R₀ N₀ 2 = threatRateA γA βA := rfl

/-- Canonical optimal fire allocation concentrating all firepower on a target achieving the largest
threatening rate among `(b_1, b_2, b_3)`. -/
noncomputable def optimalAllocation (b₁ b₂ b₃ : ℝ) : Fin 3 → ℝ :=
  if b₁ ≥ b₂ ∧ b₁ ≥ b₃ then allocR
  else if (b₂ ≥ b₁ ∧ b₁ ≥ b₃) ∨ (b₂ ≥ b₃ ∧ b₃ ≥ b₁) then allocN
  else allocA

theorem optimalAllocation_def (b₁ b₂ b₃ : ℝ) :
    optimalAllocation b₁ b₂ b₃ =
      if b₁ ≥ b₂ ∧ b₁ ≥ b₃ then allocR
      else if (b₂ ≥ b₁ ∧ b₁ ≥ b₃) ∨ (b₂ ≥ b₃ ∧ b₃ ≥ b₁) then allocN
      else allocA := rfl

/-- Relational characterization of optimal threat-based fire allocations for `(b_1, b_2, b_3)`. -/
def IsOptimalThreatAllocation (b₁ b₂ b₃ : ℝ) (π : Fin 3 → ℝ) : Prop :=
  (π = allocR ∧ b₁ ≥ b₂ ∧ b₁ ≥ b₃) ∨
  (π = allocN ∧ ((b₂ ≥ b₁ ∧ b₁ ≥ b₃) ∨ (b₂ ≥ b₃ ∧ b₃ ≥ b₁))) ∨
  (π = allocA ∧ ((b₃ ≥ b₁ ∧ b₁ ≥ b₂) ∨ (b₃ ≥ b₂ ∧ b₂ ≥ b₁)))

theorem isOptimalThreatAllocation_def (b₁ b₂ b₃ : ℝ) (π : Fin 3 → ℝ) :
    IsOptimalThreatAllocation b₁ b₂ b₃ π ↔
      (π = allocR ∧ b₁ ≥ b₂ ∧ b₁ ≥ b₃) ∨
      (π = allocN ∧ ((b₂ ≥ b₁ ∧ b₁ ≥ b₃) ∨ (b₂ ≥ b₃ ∧ b₃ ≥ b₁))) ∨
      (π = allocA ∧ ((b₃ ≥ b₁ ∧ b₁ ≥ b₂) ∨ (b₃ ≥ b₂ ∧ b₂ ≥ b₁))) := Iff.rfl

/-- Trajectory predicate for the mixed NCW Lanchester differential equation system on `[0, T]`
with constant fire allocation `\pi`. -/
def IsMixedNCWTrajOn (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ)
    (π : Fin 3 → ℝ) (T : ℝ) (B R N A : ℝ → ℝ) : Prop :=
  B 0 = B₀ ∧ R 0 = R₀ ∧ N 0 = N₀ ∧ A 0 = A₀ ∧
  ContinuousOn B (Set.Icc 0 T) ∧ ContinuousOn R (Set.Icc 0 T) ∧
  ContinuousOn N (Set.Icc 0 T) ∧ ContinuousOn A (Set.Icc 0 T) ∧
  (∀ t ∈ Set.Ioo 0 T, HasDerivAt B (-attritionFunc αd αc N₀ (N t) * R t - γA * A t) t) ∧
  (∀ t ∈ Set.Ioo 0 T, HasDerivAt R (-π 0 * βR * B t) t) ∧
  (∀ t ∈ Set.Ioo 0 T, HasDerivAt N (-π 1 * βN * B t) t) ∧
  (∀ t ∈ Set.Ioo 0 T, HasDerivAt A (-π 2 * βA * B t) t)

/-- First-stage trajectory predicate requiring `IsMixedNCWTrajOn` together with nonnegativity of
all four force levels throughout `[0, T]`. -/
def IsFirstStageTrajOn (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ)
    (π : Fin 3 → ℝ) (T : ℝ) (B R N A : ℝ → ℝ) : Prop :=
  IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A ∧
  ∀ t ∈ Set.Icc 0 T, 0 ≤ B t ∧ 0 ≤ R t ∧ 0 ≤ N t ∧ 0 ≤ A t

/-- Explicit cumulative fire function `X(t) = \int_0^t B(s)\, ds` when `\pi_1 \pi_2 = 0`. -/
noncomputable def pureCumFire (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ)
    (π : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  let c₂ := threatRateR αc βR * π 0 + threatRateN αd αc βN R₀ N₀ * π 1 + threatRateA γA βA * π 2
  let c₃ := αc * R₀ + γA * A₀
  if 0 < c₂ then
    let ω := Real.sqrt c₂
    (B₀ / ω) * Real.sinh (ω * t) + (c₃ / c₂) * (1 - Real.cosh (ω * t))
  else if c₂ = 0 then
    B₀ * t - (c₃ / 2) * t ^ 2
  else
    let ω := Real.sqrt (-c₂)
    (B₀ / ω) * Real.sin (ω * t) + (c₃ / c₂) * (1 - Real.cos (ω * t))

/-- Explicit closed-form Blue force trajectory `B(t)` when `\pi_1 \pi_2 = 0`. -/
noncomputable def pureTrajB (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ)
    (π : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  let c₂ := threatRateR αc βR * π 0 + threatRateN αd αc βN R₀ N₀ * π 1 + threatRateA γA βA * π 2
  let c₃ := αc * R₀ + γA * A₀
  if 0 < c₂ then
    let ω := Real.sqrt c₂
    B₀ * Real.cosh (ω * t) - (c₃ / ω) * Real.sinh (ω * t)
  else if c₂ = 0 then
    B₀ - c₃ * t
  else
    let ω := Real.sqrt (-c₂)
    B₀ * Real.cos (ω * t) - (c₃ / ω) * Real.sin (ω * t)

/-- Explicit closed-form Red armed force trajectory `R(t)` when `\pi_1 \pi_2 = 0`. -/
noncomputable def pureTrajR (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ)
    (π : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  R₀ - π 0 * βR * pureCumFire βR βA βN αc αd γA B₀ R₀ N₀ A₀ π t

/-- Explicit closed-form Red supply unit trajectory `N(t)` when `\pi_1 \pi_2 = 0`. -/
noncomputable def pureTrajN (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ)
    (π : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  N₀ - π 1 * βN * pureCumFire βR βA βN αc αd γA B₀ R₀ N₀ A₀ π t

/-- Explicit closed-form independent Red force trajectory `A(t)` when `\pi_1 \pi_2 = 0`. -/
noncomputable def pureTrajA (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ)
    (π : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  A₀ - π 2 * βA * pureCumFire βR βA βN αc αd γA B₀ R₀ N₀ A₀ π t

end Papers.arxiv_2104_02983
end

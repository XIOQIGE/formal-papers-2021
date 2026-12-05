module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, Seoyeon Yang,
   "Relaxation dynamics of SIR-flocks with random epidemic states", arXiv:2110.15539 (v1),
   https://arxiv.org/abs/2110.15539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Basic.Real.Basic

/-!
# SIR-Flock Model: Compartments, Coupling Weights, and Dynamical System

Defines the core mathematical objects of Sections 1 and 3 of Ha, Park, and Yang
(`arXiv:2110.15539v1`):

- The epidemic probability vector `SIRCompartment` and admissible state simplex
  `epidemicSimplex` (`\eqref{A-0-1}`).
- The similarity kernel `similarityKernel` (`\eqref{C-4}`) and the attractive/repulsive coupling
  weight functions `attrWeight` and `repWeight` (`\eqref{C-3}`, `\eqref{C-5}`, `\eqref{C-6}`,
  `\eqref{C-6-0}`).
- The distance-dependent epidemic transmission topology `interactionWeight` (`\eqref{C-1}`),
  the coupled SIR-flock interaction structure `FlockInteraction`, its concrete instantiation
  `standardFlockInteraction`, and the epidemic/spatial vector fields `epidemicDeriv`, `posDeriv`,
  and global classical solution predicate `IsSIRFlockSolution` (`\eqref{A-1}`).
- The symptom expression vector predicate `IsSymptomVector` and patient confirmation threshold
  `IsConfirmedPatient` of Section 3.3.

## Main declarations

- `Papers.arxiv_2110_15539.SIRCompartment`, `Papers.arxiv_2110_15539.epidemicSimplex`
- `Papers.arxiv_2110_15539.similarityKernel`, `Papers.arxiv_2110_15539.attrWeight`,
  `Papers.arxiv_2110_15539.repWeight`, `Papers.arxiv_2110_15539.interactionWeight`
- `Papers.arxiv_2110_15539.FlockInteraction`, `Papers.arxiv_2110_15539.standardFlockInteraction`
- `Papers.arxiv_2110_15539.posDeriv`, `Papers.arxiv_2110_15539.epidemicDeriv`,
  `Papers.arxiv_2110_15539.IsNoncollisional`, `Papers.arxiv_2110_15539.IsSIRFlockSolution`
- `Papers.arxiv_2110_15539.IsSymptomVector`, `Papers.arxiv_2110_15539.IsConfirmedPatient`
-/

public section

namespace Papers.arxiv_2110_15539

open Filter Set Topology
open scoped BigOperators RealInnerProductSpace

/-! ### Epidemic Probability Simplex and Coupling Weight Functions -/

/-- Epidemic probability triple `W = (S, I, R) ∈ ℝ × ℝ × ℝ` representing susceptible, infected,
and recovered probabilities (`\eqref{A-0-1}`). -/
abbrev SIRCompartment : Type := ℝ × ℝ × ℝ

/-- Susceptible component `S` of `W = (S, I, R)`. -/
abbrev SIRCompartment.S (W : SIRCompartment) : ℝ := W.1

/-- Infected component `I` of `W = (S, I, R)`. -/
abbrev SIRCompartment.I (W : SIRCompartment) : ℝ := W.2.1

/-- Recovered component `R` of `W = (S, I, R)`. -/
abbrev SIRCompartment.R (W : SIRCompartment) : ℝ := W.2.2

/-- Definitional unfolding of `SIRCompartment.S`. -/
lemma SIRCompartment.S_def (W : SIRCompartment) : W.S = W.1 := by rfl

/-- Definitional unfolding of `SIRCompartment.I`. -/
lemma SIRCompartment.I_def (W : SIRCompartment) : W.I = W.2.1 := by rfl

/-- Definitional unfolding of `SIRCompartment.R`. -/
lemma SIRCompartment.R_def (W : SIRCompartment) : W.R = W.2.2 := by rfl

@[simp]
lemma SIRCompartment.S_mk (s i r : ℝ) : SIRCompartment.S (s, i, r) = s := by rfl

@[simp]
lemma SIRCompartment.I_mk (s i r : ℝ) : SIRCompartment.I (s, i, r) = i := by rfl

@[simp]
lemma SIRCompartment.R_mk (s i r : ℝ) : SIRCompartment.R (s, i, r) = r := by rfl

/-- Eta expansion for `SIRCompartment`. -/
lemma SIRCompartment.mk_SIR (W : SIRCompartment) : (W.S, W.I, W.R) = W := by rfl

lemma SIRCompartment.ext_iff {W₁ W₂ : SIRCompartment} :
    W₁ = W₂ ↔ W₁.S = W₂.S ∧ W₁.I = W₂.I ∧ W₁.R = W₂.R := by
  rcases W₁ with ⟨s₁, i₁, r₁⟩
  rcases W₂ with ⟨s₂, i₂, r₂⟩
  simp [Prod.ext_iff]

/-- The admissible epidemic state simplex
`𝒮 = {(S, I, R) ∈ [0, 1]^3 : S + I + R = 1}` (`\eqref{A-0-1}`). -/
def epidemicSimplex : Set SIRCompartment :=
  {W | 0 ≤ W.S ∧ W.S ≤ 1 ∧ 0 ≤ W.I ∧ W.I ≤ 1 ∧ 0 ≤ W.R ∧ W.R ≤ 1 ∧ W.S + W.I + W.R = 1}

/-- Definitional unfolding of `epidemicSimplex`. -/
lemma epidemicSimplex_def :
    epidemicSimplex =
      {W | 0 ≤ W.S ∧ W.S ≤ 1 ∧ 0 ≤ W.I ∧ W.I ≤ 1 ∧ 0 ≤ W.R ∧ W.R ≤ 1 ∧ W.S + W.I + W.R = 1} := by
  rfl

@[simp, grind =]
lemma mem_epidemicSimplex_iff {W : SIRCompartment} :
    W ∈ epidemicSimplex ↔
      0 ≤ W.S ∧ W.S ≤ 1 ∧ 0 ≤ W.I ∧ W.I ≤ 1 ∧ 0 ≤ W.R ∧ W.R ≤ 1 ∧ W.S + W.I + W.R = 1 := by
  rfl

/-- Characterization of `epidemicSimplex` by componentwise nonnegativity and unit total mass. -/
lemma mem_epidemicSimplex_of_nonneg {W : SIRCompartment} (hS : 0 ≤ W.S) (hI : 0 ≤ W.I)
    (hR : 0 ≤ W.R) (hsum : W.S + W.I + W.R = 1) : W ∈ epidemicSimplex := by
  exact ⟨hS, by linarith, hI, by linarith, hR, by linarith, hsum⟩

/-- Similarity kernel `G(W₁, W₂) = (S₁ + R₁)(S₂ + R₂) + I₁ I₂` (`\eqref{C-4}`). -/
def similarityKernel (W₁ W₂ : SIRCompartment) : ℝ :=
  (W₁.S + W₁.R) * (W₂.S + W₂.R) + W₁.I * W₂.I

/-- Definitional unfolding of `similarityKernel`. -/
lemma similarityKernel_def (W₁ W₂ : SIRCompartment) :
    similarityKernel W₁ W₂ = (W₁.S + W₁.R) * (W₂.S + W₂.R) + W₁.I * W₂.I := by rfl

@[grind =]
lemma similarityKernel_comm (W₁ W₂ : SIRCompartment) :
    similarityKernel W₁ W₂ = similarityKernel W₂ W₁ := by
  simp only [similarityKernel]; ring

/-- On `epidemicSimplex`, `G(W₁, W₂) = (1 - I₁)(1 - I₂) + I₁ I₂` (`\eqref{C-4}`). -/
lemma similarityKernel_eq_of_mem {W₁ W₂ : SIRCompartment}
    (h₁ : W₁ ∈ epidemicSimplex) (h₂ : W₂ ∈ epidemicSimplex) :
    similarityKernel W₁ W₂ = (1 - W₁.I) * (1 - W₂.I) + W₁.I * W₂.I := by
  rw [mem_epidemicSimplex_iff] at h₁ h₂
  have h1 : W₁.S + W₁.R = 1 - W₁.I := by linarith [h₁.2.2.2.2.2.2]
  have h2 : W₂.S + W₂.R = 1 - W₂.I := by linarith [h₂.2.2.2.2.2.2]
  rw [similarityKernel, h1, h2]

/-- Lower and upper bounds `0 ≤ G(W₁, W₂) ≤ 1` on `epidemicSimplex` (`\eqref{C-5}`). -/
theorem similarityKernel_mem_Icc {W₁ W₂ : SIRCompartment}
    (h₁ : W₁ ∈ epidemicSimplex) (h₂ : W₂ ∈ epidemicSimplex) :
    similarityKernel W₁ W₂ ∈ Icc 0 1 := by
  rw [similarityKernel_eq_of_mem h₁ h₂]
  rw [mem_epidemicSimplex_iff] at h₁ h₂
  constructor <;> nlinarith [h₁.2.2.1, h₁.2.2.2.1, h₂.2.2.1, h₂.2.2.2.1]

/-- Attractive coupling weight `Ψ_a(W₁, W₂) = (S₁ + R₁)(S₂ + R₂) + I₁ I₂ + ε_a`
(`\eqref{C-3}`, `\eqref{C-6}`). -/
def attrWeight (ε_a : ℝ) (W₁ W₂ : SIRCompartment) : ℝ :=
  similarityKernel W₁ W₂ + ε_a

/-- Definitional unfolding of `attrWeight`. -/
lemma attrWeight_def (ε_a : ℝ) (W₁ W₂ : SIRCompartment) :
    attrWeight ε_a W₁ W₂ = similarityKernel W₁ W₂ + ε_a := by rfl

/-- Repulsive coupling weight `Ψ_r(W₁, W₂) = (S₁ + R₁) I₂ + (S₂ + R₂) I₁ + ε_r`
(`\eqref{C-3}`, `\eqref{C-6}`). -/
def repWeight (ε_r : ℝ) (W₁ W₂ : SIRCompartment) : ℝ :=
  (W₁.S + W₁.R) * W₂.I + (W₂.S + W₂.R) * W₁.I + ε_r

/-- Definitional unfolding of `repWeight`. -/
lemma repWeight_def (ε_r : ℝ) (W₁ W₂ : SIRCompartment) :
    repWeight ε_r W₁ W₂ = (W₁.S + W₁.R) * W₂.I + (W₂.S + W₂.R) * W₁.I + ε_r := by rfl

@[grind =]
lemma attrWeight_comm (ε_a : ℝ) (W₁ W₂ : SIRCompartment) :
    attrWeight ε_a W₁ W₂ = attrWeight ε_a W₂ W₁ := by
  simp only [attrWeight, similarityKernel_comm]

@[grind =]
lemma repWeight_comm (ε_r : ℝ) (W₁ W₂ : SIRCompartment) :
    repWeight ε_r W₁ W₂ = repWeight ε_r W₂ W₁ := by
  simp only [repWeight]; ring

/-- On `epidemicSimplex`, `Ψ_r(W₁, W₂) = 1 + ε_r - G(W₁, W₂)` (`\eqref{C-6}`). -/
lemma repWeight_eq_one_add_sub_similarityKernel {ε_r : ℝ} {W₁ W₂ : SIRCompartment}
    (h₁ : W₁ ∈ epidemicSimplex) (h₂ : W₂ ∈ epidemicSimplex) :
    repWeight ε_r W₁ W₂ = 1 + ε_r - similarityKernel W₁ W₂ := by
  rw [repWeight, similarityKernel_eq_of_mem h₁ h₂]
  rw [mem_epidemicSimplex_iff] at h₁ h₂
  have h1 : W₁.S + W₁.R = 1 - W₁.I := by linarith [h₁.2.2.2.2.2.2]
  have h2 : W₂.S + W₂.R = 1 - W₂.I := by linarith [h₂.2.2.2.2.2.2]
  rw [h1, h2]; ring

/-- Uniform bounds `ε_a ≤ Ψ_a(W₁, W₂) ≤ 1 + ε_a` on `epidemicSimplex` (`\eqref{C-6-0}`). -/
theorem attrWeight_mem_Icc {ε_a : ℝ} {W₁ W₂ : SIRCompartment}
    (h₁ : W₁ ∈ epidemicSimplex) (h₂ : W₂ ∈ epidemicSimplex) :
    attrWeight ε_a W₁ W₂ ∈ Icc ε_a (1 + ε_a) := by
  have hG := similarityKernel_mem_Icc h₁ h₂
  rw [attrWeight]
  exact ⟨by linarith [hG.1], by linarith [hG.2]⟩

/-- Uniform bounds `ε_r ≤ Ψ_r(W₁, W₂) ≤ 1 + ε_r` on `epidemicSimplex` (`\eqref{C-6-0}`). -/
theorem repWeight_mem_Icc {ε_r : ℝ} {W₁ W₂ : SIRCompartment}
    (h₁ : W₁ ∈ epidemicSimplex) (h₂ : W₂ ∈ epidemicSimplex) :
    repWeight ε_r W₁ W₂ ∈ Icc ε_r (1 + ε_r) := by
  have hG := similarityKernel_mem_Icc h₁ h₂
  rw [repWeight_eq_one_add_sub_similarityKernel h₁ h₂]
  exact ⟨by linarith [hG.2], by linarith [hG.1]⟩

/-- Asymptotic-defect identity `Ψ_a(W₁, W₂) - (1 + ε_a) = 2 I₁ I₂ - I₁ - I₂` on `epidemicSimplex`.
-/
lemma attrWeight_sub_max {ε_a : ℝ} {W₁ W₂ : SIRCompartment}
    (h₁ : W₁ ∈ epidemicSimplex) (h₂ : W₂ ∈ epidemicSimplex) :
    attrWeight ε_a W₁ W₂ - (1 + ε_a) = 2 * W₁.I * W₂.I - W₁.I - W₂.I := by
  rw [attrWeight, similarityKernel_eq_of_mem h₁ h₂]; ring

/-- Asymptotic-defect identity `Ψ_r(W₁, W₂) - ε_r = I₁ + I₂ - 2 I₁ I₂` on `epidemicSimplex`. -/
lemma repWeight_sub_min {ε_r : ℝ} {W₁ W₂ : SIRCompartment}
    (h₁ : W₁ ∈ epidemicSimplex) (h₂ : W₂ ∈ epidemicSimplex) :
    repWeight ε_r W₁ W₂ - ε_r = W₁.I + W₂.I - 2 * W₁.I * W₂.I := by
  rw [repWeight_eq_one_add_sub_similarityKernel h₁ h₂, similarityKernel_eq_of_mem h₁ h₂]; ring

/-- Sharp infection-defect bound `|Ψ_a(W₁, W₂) - (1 + ε_a)| ≤ I₁ + I₂` on `epidemicSimplex`. -/
lemma abs_attrWeight_sub_max_le {ε_a : ℝ} {W₁ W₂ : SIRCompartment}
    (h₁ : W₁ ∈ epidemicSimplex) (h₂ : W₂ ∈ epidemicSimplex) :
    |attrWeight ε_a W₁ W₂ - (1 + ε_a)| ≤ W₁.I + W₂.I := by
  rw [attrWeight_sub_max h₁ h₂, abs_le]
  rw [mem_epidemicSimplex_iff] at h₁ h₂
  constructor <;> nlinarith [h₁.2.2.1, h₁.2.2.2.1, h₂.2.2.1, h₂.2.2.2.1]

/-- Sharp infection-defect bound `|Ψ_r(W₁, W₂) - ε_r| ≤ I₁ + I₂` on `epidemicSimplex`. -/
lemma abs_repWeight_sub_min_le {ε_r : ℝ} {W₁ W₂ : SIRCompartment}
    (h₁ : W₁ ∈ epidemicSimplex) (h₂ : W₂ ∈ epidemicSimplex) :
    |repWeight ε_r W₁ W₂ - ε_r| ≤ W₁.I + W₂.I := by
  rw [repWeight_sub_min h₁ h₂, abs_le]
  rw [mem_epidemicSimplex_iff] at h₁ h₂
  constructor <;> nlinarith [h₁.2.2.1, h₁.2.2.2.1, h₂.2.2.1, h₂.2.2.2.1]

/-! ### Interaction Topology and Coupled SIR-Flock Interaction Structure -/

/-- Distance-dependent epidemic interaction weight `a^{ij}(x)` (`\eqref{C-1}`):
`0` on the diagonal `i = j`, and `(‖x_i - x_j‖ + L) ^ (-γ)` for `i ≠ j`. -/
noncomputable def interactionWeight {N d : ℕ} (L γ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) : ℝ :=
  if i = j then 0 else (‖x i - x j‖ + L) ^ (-γ)

/-- Definitional unfolding of `interactionWeight`. -/
lemma interactionWeight_def {N d : ℕ} (L γ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) :
    interactionWeight L γ x i j = if i = j then 0 else (‖x i - x j‖ + L) ^ (-γ) := by rfl

@[simp, grind =]
lemma interactionWeight_self {N d : ℕ} (L γ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) : interactionWeight L γ x i i = 0 := by
  simp [interactionWeight]

lemma interactionWeight_of_ne_rpow {N d : ℕ} (L γ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {i j : Fin N} (hij : i ≠ j) :
    interactionWeight L γ x i j = (‖x i - x j‖ + L) ^ (-γ) := by
  simp [interactionWeight, hij]

lemma interactionWeight_of_ne {N d : ℕ} {L : ℝ} (hL : 0 < L) (γ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {i j : Fin N} (hij : i ≠ j) :
    interactionWeight L γ x i j = ((‖x i - x j‖ + L) ^ γ)⁻¹ := by
  have hpos : 0 ≤ ‖x i - x j‖ + L := add_nonneg (norm_nonneg _) hL.le
  simp [interactionWeight, hij, Real.rpow_neg hpos]

lemma interactionWeight_nonneg {N d : ℕ} {L : ℝ} (hL : 0 < L) (γ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    0 ≤ interactionWeight L γ x i j := by
  by_cases hij : i = j
  · simp only [interactionWeight, hij, ↓reduceIte, le_refl]
  · simp only [interactionWeight, hij, ↓reduceIte]
    exact Real.rpow_nonneg (add_nonneg (norm_nonneg _) hL.le) _

lemma interactionWeight_le {N d : ℕ} {L γ : ℝ} (hL : 0 < L) (hγ : 0 ≤ γ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    interactionWeight L γ x i j ≤ L ^ (-γ) := by
  by_cases hij : i = j
  · simp only [interactionWeight, hij, ↓reduceIte]
    exact Real.rpow_nonneg hL.le _
  · rw [interactionWeight_of_ne hL γ x hij, Real.rpow_neg hL.le]
    have hpow : L ^ γ ≤ (‖x i - x j‖ + L) ^ γ :=
      Real.rpow_le_rpow hL.le (le_add_of_nonneg_left (norm_nonneg _)) hγ
    exact inv_anti₀ (Real.rpow_pos_of_pos hL γ) hpow

lemma interactionWeight_comm {N d : ℕ} (L γ : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) : interactionWeight L γ x i j = interactionWeight L γ x j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [interactionWeight, hij, hji, ↓reduceIte, norm_sub_rev]

/-- Coupled SIR-flock interaction structure for an `N`-particle ensemble (`\eqref{A-1}`):
`2 ≤ N`, power-law exponents `1 ≤ α < β` (`\eqref{Assumption-1}`), spatial transmission kernel
constants `L > 0`, `γ ≥ 0` (`\eqref{C-1}`), social-distancing floors `ε_a, ε_r > 0`
(`\eqref{C-6-0}`), nonnegative coupling strengths `κ₁, κ₂, κ₃`, and positive recovery rates
`b i > 0`. -/
@[ext]
structure FlockInteraction (N : ℕ) where
  /-- Number of particles satisfies `2 ≤ N`. -/
  hN : 2 ≤ N
  /-- Attractive force exponent `α`. -/
  α : ℝ
  /-- Repulsive force exponent `β`. -/
  β : ℝ
  /-- Lower bound `1 ≤ α` (`\eqref{Assumption-1}`). -/
  hα : 1 ≤ α
  /-- Dominance of short-range repulsion `α < β` (`\eqref{Assumption-1}`). -/
  hαβ : α < β
  /-- Spatial interaction length scale `L > 0` (`\eqref{C-1}`). -/
  L : ℝ
  /-- Positivity of `L`. -/
  hL : 0 < L
  /-- Spatial interaction decay exponent `γ ≥ 0` (`\eqref{C-1}`). -/
  γ : ℝ
  /-- Nonnegativity of `γ`. -/
  hγ : 0 ≤ γ
  /-- Attractive social-distancing floor `ε_a > 0` (`\eqref{C-6-0}`). -/
  ε_a : ℝ
  /-- Positivity of `ε_a`. -/
  hε_a : 0 < ε_a
  /-- Repulsive social-distancing floor `ε_r > 0` (`\eqref{C-6-0}`). -/
  ε_r : ℝ
  /-- Positivity of `ε_r`. -/
  hε_r : 0 < ε_r
  /-- Epidemic transmission coupling strength `κ₁ ≥ 0`. -/
  κ₁ : ℝ
  /-- Nonnegativity of `κ₁`. -/
  hκ₁ : 0 ≤ κ₁
  /-- Attractive spatial coupling strength `κ₂ ≥ 0`. -/
  κ₂ : ℝ
  /-- Nonnegativity of `κ₂`. -/
  hκ₂ : 0 ≤ κ₂
  /-- Repulsive spatial coupling strength `κ₃ ≥ 0`. -/
  κ₃ : ℝ
  /-- Nonnegativity of `κ₃`. -/
  hκ₃ : 0 ≤ κ₃
  /-- Particle-wise natural recovery rates `b^i > 0`. -/
  b : Fin N → ℝ
  /-- Positivity of every recovery rate `b^i`. -/
  hb : ∀ i, 0 < b i

/-- Concrete benchmark `FlockInteraction N` matching Section 7 (`SIR.tex` lines 1391, 1418–1420):
`α = 1`, `β = 2`, `L = 3`, `γ = 3`, `ε_a = ε_r = 1/5`, `κ₁ = 1`, `κ₂ = 1`, `κ₃ = 5`, `b_i = 1`. -/
noncomputable def standardFlockInteraction (N : ℕ) (hN : 2 ≤ N) : FlockInteraction N where
  hN := hN
  α := 1
  β := 2
  hα := le_rfl
  hαβ := one_lt_two
  L := 3
  hL := by norm_num
  γ := 3
  hγ := by norm_num
  ε_a := 1 / 5
  hε_a := by norm_num
  ε_r := 1 / 5
  hε_r := by norm_num
  κ₁ := 1
  hκ₁ := zero_le_one
  κ₂ := 1
  hκ₂ := zero_le_one
  κ₃ := 5
  hκ₃ := by norm_num
  b := fun _ ↦ 1
  hb := fun _ ↦ one_pos

/-- Upper bound `M_a = 1 + ε_a` on the attractive weight `Ψ_a` (`\eqref{C-6-0}`). -/
def FlockInteraction.Ma {N : ℕ} (P : FlockInteraction N) : ℝ := 1 + P.ε_a

/-- Upper bound `M_r = 1 + ε_r` on the repulsive weight `Ψ_r` (`\eqref{C-6-0}`). -/
def FlockInteraction.Mr {N : ℕ} (P : FlockInteraction N) : ℝ := 1 + P.ε_r

/-- Definitional unfolding of `FlockInteraction.Ma`. -/
lemma FlockInteraction.Ma_def {N : ℕ} (P : FlockInteraction N) : P.Ma = 1 + P.ε_a := by rfl

/-- Definitional unfolding of `FlockInteraction.Mr`. -/
lemma FlockInteraction.Mr_def {N : ℕ} (P : FlockInteraction N) : P.Mr = 1 + P.ε_r := by rfl

lemma FlockInteraction.Ma_pos {N : ℕ} (P : FlockInteraction N) : 0 < P.Ma := by
  rw [FlockInteraction.Ma_def]; linarith [P.hε_a]

lemma FlockInteraction.Mr_pos {N : ℕ} (P : FlockInteraction N) : 0 < P.Mr := by
  rw [FlockInteraction.Mr_def]; linarith [P.hε_r]

lemma FlockInteraction.β_pos {N : ℕ} (P : FlockInteraction N) : 0 < P.β := by
  linarith [P.hα, P.hαβ]

lemma FlockInteraction.one_lt_β {N : ℕ} (P : FlockInteraction N) : 1 < P.β := by
  linarith [P.hα, P.hαβ]

lemma FlockInteraction.β_sub_α_pos {N : ℕ} (P : FlockInteraction N) : 0 < P.β - P.α := by
  exact sub_pos.2 P.hαβ

/-! ### SIR-Flock Right-Hand Sides and Classical Solution Predicate -/

/-- Spatial velocity vector field of particle `i` in the SIR-flock system `\eqref{A-1}`:
`(κ₂ / N) ∑_{j ≠ i} Ψ_a(W_i, W_j) (x_j - x_i) / ‖x_j - x_i‖ ^ α`
`+ (κ₃ / N) ∑_{j ≠ i} Ψ_r(W_i, W_j) (x_i - x_j) / ‖x_i - x_j‖ ^ β`. -/
noncomputable def posDeriv {N d : ℕ} (P : FlockInteraction N)
    (W : Fin N → SIRCompartment) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  (P.κ₂ / N) • ∑ j ∈ Finset.univ.erase i,
      (attrWeight P.ε_a (W i) (W j) * ‖x j - x i‖ ^ (-P.α)) • (x j - x i) +
    (P.κ₃ / N) • ∑ j ∈ Finset.univ.erase i,
      (repWeight P.ε_r (W i) (W j) * ‖x i - x j‖ ^ (-P.β)) • (x i - x j)

/-- Definitional unfolding of `posDeriv`. -/
lemma posDeriv_def {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    posDeriv P W x i =
      (P.κ₂ / N) • ∑ j ∈ Finset.univ.erase i,
          (attrWeight P.ε_a (W i) (W j) * ‖x j - x i‖ ^ (-P.α)) • (x j - x i) +
        (P.κ₃ / N) • ∑ j ∈ Finset.univ.erase i,
          (repWeight P.ε_r (W i) (W j) * ‖x i - x j‖ ^ (-P.β)) • (x i - x j) := by
  rfl

/-- Equivalent `x_j - x_i` difference form of `posDeriv` (`\eqref{C-2}`). -/
lemma posDeriv_eq_sub {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    posDeriv P W x i =
      (P.κ₂ / N) • ∑ j ∈ Finset.univ.erase i,
          (attrWeight P.ε_a (W i) (W j) * ‖x j - x i‖ ^ (-P.α)) • (x j - x i) -
        (P.κ₃ / N) • ∑ j ∈ Finset.univ.erase i,
          (repWeight P.ε_r (W i) (W j) * ‖x j - x i‖ ^ (-P.β)) • (x j - x i) := by
  rw [posDeriv, sub_eq_add_neg, ← smul_neg]
  congr 2
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_sub_rev (x i) (x j), ← smul_neg, neg_sub]

/-- Total spatial interaction force vanishes by pairwise skew-symmetry (`\eqref{NNN-0}`). -/
lemma sum_posDeriv_eq_zero {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ∑ i : Fin N, posDeriv P W x i = 0 := by
  have hskew : ∀ (K : Fin N → Fin N → ℝ),
      (∀ i j, K i j = K j i) →
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, K i j • (x j - x i) = 0 := fun K hsym ↦ by
    have hdiag : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, K i j • (x j - x i) =
        ∑ j : Fin N, K i j • (x j - x i) := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sub_self, smul_zero, zero_add]
    simp_rw [hdiag]
    have hneg : ∑ i : Fin N, ∑ j : Fin N, K i j • (x j - x i) =
        -(∑ i : Fin N, ∑ j : Fin N, K i j • (x j - x i)) := by
      calc ∑ i : Fin N, ∑ j : Fin N, K i j • (x j - x i)
          = ∑ j : Fin N, ∑ i : Fin N, K i j • (x j - x i) := Finset.sum_comm
        _ = ∑ j : Fin N, ∑ i : Fin N, (-(K j i • (x i - x j))) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hsym i j, ← smul_neg, neg_sub]
        _ = -(∑ i : Fin N, ∑ j : Fin N, K i j • (x j - x i)) := by
            simp only [Finset.sum_neg_distrib]
    have h2 : (2 : ℝ) • ∑ i : Fin N, ∑ j : Fin N, K i j • (x j - x i) = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [hneg]
      exact add_neg_cancel _
    exact smul_eq_zero.1 h2 |>.resolve_left (by norm_num)
  have h1 : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      (attrWeight P.ε_a (W i) (W j) * ‖x j - x i‖ ^ (-P.α)) • (x j - x i) = 0 :=
    hskew (fun i j ↦ attrWeight P.ε_a (W i) (W j) * ‖x j - x i‖ ^ (-P.α))
      fun i j ↦ by rw [attrWeight_comm, norm_sub_rev]
  have h2 : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      (repWeight P.ε_r (W i) (W j) * ‖x i - x j‖ ^ (-P.β)) • (x i - x j) = 0 := by
    have h := hskew (fun i j ↦ repWeight P.ε_r (W i) (W j) * ‖x i - x j‖ ^ (-P.β))
      fun i j ↦ by rw [repWeight_comm, norm_sub_rev]
    have hneg : ∀ i j : Fin N,
        (repWeight P.ε_r (W i) (W j) * ‖x i - x j‖ ^ (-P.β)) • (x i - x j) =
          -((repWeight P.ε_r (W i) (W j) * ‖x i - x j‖ ^ (-P.β)) • (x j - x i)) := fun i j ↦ by
      rw [← smul_neg, neg_sub]
    simp_rw [hneg, Finset.sum_neg_distrib, h, neg_zero]
  simp only [posDeriv_def, Finset.sum_add_distrib, ← Finset.smul_sum, h1, h2, smul_zero, add_zero]

/-- Epidemic right-hand side for particle `i` in `\eqref{A-1}`:
`(-κ₁ ∑_j a^{ij}(x) S_i I_j, κ₁ ∑_j a^{ij}(x) S_i I_j - b^i I_i, b^i I_i)`. -/
noncomputable def epidemicDeriv {N d : ℕ} (P : FlockInteraction N)
    (W : Fin N → SIRCompartment) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    SIRCompartment :=
  let flux := P.κ₁ * ∑ j : Fin N, interactionWeight P.L P.γ x i j * (W i).S * (W j).I
  (-flux, flux - P.b i * (W i).I, P.b i * (W i).I)

/-- Definitional unfolding of `epidemicDeriv`. -/
lemma epidemicDeriv_def {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    epidemicDeriv P W x i =
      (-(P.κ₁ * ∑ j : Fin N, interactionWeight P.L P.γ x i j * (W i).S * (W j).I),
        P.κ₁ * ∑ j : Fin N, interactionWeight P.L P.γ x i j * (W i).S * (W j).I -
          P.b i * (W i).I,
        P.b i * (W i).I) := by
  rfl

@[simp, grind =]
lemma epidemicDeriv_S {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (epidemicDeriv P W x i).S =
      -(P.κ₁ * ∑ j : Fin N, interactionWeight P.L P.γ x i j * (W i).S * (W j).I) := by rfl

@[simp, grind =]
lemma epidemicDeriv_I {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (epidemicDeriv P W x i).I =
      P.κ₁ * ∑ j : Fin N, interactionWeight P.L P.γ x i j * (W i).S * (W j).I -
        P.b i * (W i).I := by rfl

@[simp, grind =]
lemma epidemicDeriv_R {N d : ℕ} (P : FlockInteraction N) (W : Fin N → SIRCompartment)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (epidemicDeriv P W x i).R = P.b i * (W i).I := by rfl

/-- Non-collisional predicate on a spatial configuration `x`: distinct particles occupy distinct
positions (`∀ i ≠ j, x i ≠ x j`). -/
def IsNoncollisional {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i j : Fin N, i ≠ j → x i ≠ x j

/-- Definitional unfolding of `IsNoncollisional`. -/
lemma isNoncollisional_def {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsNoncollisional x = ∀ i j : Fin N, i ≠ j → x i ≠ x j := by rfl

@[simp, grind =]
lemma isNoncollisional_iff {N d : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsNoncollisional x ↔ ∀ i j : Fin N, i ≠ j → x i ≠ x j := by rfl

/-- Predicate stating that `(W, x)` is a global non-collisional classical solution to the
SIR-flock Cauchy problem `\eqref{A-1}` on `[0, ∞)` with initial state `(W₀, x₀)`. -/
def IsSIRFlockSolution {N d : ℕ} (P : FlockInteraction N) (W₀ : Fin N → SIRCompartment)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (W : ℝ → Fin N → SIRCompartment)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, W₀ i ∈ epidemicSimplex) ∧
  (∀ t ≥ 0, IsNoncollisional (x t)) ∧
  ContinuousOn W (Ici 0) ∧ ContinuousOn x (Ici 0) ∧
  W 0 = W₀ ∧ x 0 = x₀ ∧
  (∀ t ∈ Ici 0, ∀ i,
    HasDerivWithinAt (fun s ↦ W s i) (epidemicDeriv P (W t) (x t) i) (Ici 0) t) ∧
  (∀ t ∈ Ici 0, ∀ i,
    HasDerivWithinAt (fun s ↦ x s i) (posDeriv P (W t) (x t) i) (Ici 0) t)

/-- Definitional unfolding of `IsSIRFlockSolution`. -/
lemma isSIRFlockSolution_def {N d : ℕ} (P : FlockInteraction N) (W₀ : Fin N → SIRCompartment)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (W : ℝ → Fin N → SIRCompartment)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsSIRFlockSolution P W₀ x₀ W x =
      ((∀ i, W₀ i ∈ epidemicSimplex) ∧
      (∀ t ≥ 0, IsNoncollisional (x t)) ∧
      ContinuousOn W (Ici 0) ∧ ContinuousOn x (Ici 0) ∧
      W 0 = W₀ ∧ x 0 = x₀ ∧
      (∀ t ∈ Ici 0, ∀ i,
        HasDerivWithinAt (fun s ↦ W s i) (epidemicDeriv P (W t) (x t) i) (Ici 0) t) ∧
      (∀ t ∈ Ici 0, ∀ i,
        HasDerivWithinAt (fun s ↦ x s i) (posDeriv P (W t) (x t) i) (Ici 0) t)) := by
  rfl

@[grind =]
lemma isSIRFlockSolution_iff {N d : ℕ} {P : FlockInteraction N} {W₀ : Fin N → SIRCompartment}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {W : ℝ → Fin N → SIRCompartment}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} :
    IsSIRFlockSolution P W₀ x₀ W x ↔
      (∀ i, W₀ i ∈ epidemicSimplex) ∧
      (∀ t ≥ 0, IsNoncollisional (x t)) ∧
      ContinuousOn W (Ici 0) ∧ ContinuousOn x (Ici 0) ∧
      W 0 = W₀ ∧ x 0 = x₀ ∧
      (∀ t ∈ Ici 0, ∀ i,
        HasDerivWithinAt (fun s ↦ W s i) (epidemicDeriv P (W t) (x t) i) (Ici 0) t) ∧
      (∀ t ∈ Ici 0, ∀ i,
        HasDerivWithinAt (fun s ↦ x s i) (posDeriv P (W t) (x t) i) (Ici 0) t) := by
  rfl

section SolutionAPI

variable {N d : ℕ} {P : FlockInteraction N} {W₀ : Fin N → SIRCompartment}
  {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {W : ℝ → Fin N → SIRCompartment}
  {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}

lemma IsSIRFlockSolution.init_mem_simplex (h : IsSIRFlockSolution P W₀ x₀ W x) (i : Fin N) :
    W₀ i ∈ epidemicSimplex := by exact h.1 i

lemma IsSIRFlockSolution.noncollisional (h : IsSIRFlockSolution P W₀ x₀ W x) {t : ℝ} (ht : 0 ≤ t) :
    IsNoncollisional (x t) := by exact h.2.1 t ht

lemma IsSIRFlockSolution.continuousOn_W (h : IsSIRFlockSolution P W₀ x₀ W x) :
    ContinuousOn W (Ici 0) := by exact h.2.2.1

lemma IsSIRFlockSolution.continuousOn_x (h : IsSIRFlockSolution P W₀ x₀ W x) :
    ContinuousOn x (Ici 0) := by exact h.2.2.2.1

lemma IsSIRFlockSolution.W_zero (h : IsSIRFlockSolution P W₀ x₀ W x) : W 0 = W₀ := by
  exact h.2.2.2.2.1

lemma IsSIRFlockSolution.x_zero (h : IsSIRFlockSolution P W₀ x₀ W x) : x 0 = x₀ := by
  exact h.2.2.2.2.2.1

lemma IsSIRFlockSolution.hasDerivWithinAt_W (h : IsSIRFlockSolution P W₀ x₀ W x) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin N) :
    HasDerivWithinAt (fun s ↦ W s i) (epidemicDeriv P (W t) (x t) i) (Ici 0) t := by
  exact h.2.2.2.2.2.2.1 t ht i

lemma IsSIRFlockSolution.hasDerivWithinAt_x (h : IsSIRFlockSolution P W₀ x₀ W x) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin N) :
    HasDerivWithinAt (fun s ↦ x s i) (posDeriv P (W t) (x t) i) (Ici 0) t := by
  exact h.2.2.2.2.2.2.2 t ht i

lemma IsSIRFlockSolution.hasDerivWithinAt_S (h : IsSIRFlockSolution P W₀ x₀ W x) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin N) :
    HasDerivWithinAt (fun s ↦ (W s i).S)
      (-(P.κ₁ * ∑ j : Fin N, interactionWeight P.L P.γ (x t) i j * (W t i).S * (W t j).I))
      (Ici 0) t := by
  exact (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
    (h.hasDerivWithinAt_W ht i)

lemma IsSIRFlockSolution.hasDerivWithinAt_I (h : IsSIRFlockSolution P W₀ x₀ W x) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin N) :
    HasDerivWithinAt (fun s ↦ (W s i).I)
      (P.κ₁ * ∑ j : Fin N, interactionWeight P.L P.γ (x t) i j * (W t i).S * (W t j).I -
        P.b i * (W t i).I) (Ici 0) t := by
  exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t
    (h.hasDerivWithinAt_W ht i)

lemma IsSIRFlockSolution.hasDerivWithinAt_R (h : IsSIRFlockSolution P W₀ x₀ W x) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin N) :
    HasDerivWithinAt (fun s ↦ (W s i).R) (P.b i * (W t i).I) (Ici 0) t := by
  exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t
    (h.hasDerivWithinAt_W ht i)

lemma IsSIRFlockSolution.hasDerivAt_W (h : IsSIRFlockSolution P W₀ x₀ W x) {t : ℝ} (ht : 0 < t)
    (i : Fin N) :
    HasDerivAt (fun s ↦ W s i) (epidemicDeriv P (W t) (x t) i) t := by
  exact (h.hasDerivWithinAt_W ht.le i).hasDerivAt (Ici_mem_nhds ht)

lemma IsSIRFlockSolution.hasDerivAt_x (h : IsSIRFlockSolution P W₀ x₀ W x) {t : ℝ} (ht : 0 < t)
    (i : Fin N) :
    HasDerivAt (fun s ↦ x s i) (posDeriv P (W t) (x t) i) t := by
  exact (h.hasDerivWithinAt_x ht.le i).hasDerivAt (Ici_mem_nhds ht)

lemma IsSIRFlockSolution.hasDerivAt_S (h : IsSIRFlockSolution P W₀ x₀ W x) {t : ℝ} (ht : 0 < t)
    (i : Fin N) :
    HasDerivAt (fun s ↦ (W s i).S)
      (-(P.κ₁ * ∑ j : Fin N, interactionWeight P.L P.γ (x t) i j * (W t i).S * (W t j).I)) t := by
  exact (h.hasDerivWithinAt_S ht.le i).hasDerivAt (Ici_mem_nhds ht)

lemma IsSIRFlockSolution.hasDerivAt_I (h : IsSIRFlockSolution P W₀ x₀ W x) {t : ℝ} (ht : 0 < t)
    (i : Fin N) :
    HasDerivAt (fun s ↦ (W s i).I)
      (P.κ₁ * ∑ j : Fin N, interactionWeight P.L P.γ (x t) i j * (W t i).S * (W t j).I -
        P.b i * (W t i).I) t := by
  exact (h.hasDerivWithinAt_I ht.le i).hasDerivAt (Ici_mem_nhds ht)

lemma IsSIRFlockSolution.hasDerivAt_R (h : IsSIRFlockSolution P W₀ x₀ W x) {t : ℝ} (ht : 0 < t)
    (i : Fin N) :
    HasDerivAt (fun s ↦ (W s i).R) (P.b i * (W t i).I) t := by
  exact (h.hasDerivWithinAt_R ht.le i).hasDerivAt (Ici_mem_nhds ht)

lemma IsSIRFlockSolution.continuousOn_S (h : IsSIRFlockSolution P W₀ x₀ W x) (i : Fin N) :
    ContinuousOn (fun s ↦ (W s i).S) (Ici 0) := by
  exact continuous_fst.comp_continuousOn ((continuous_apply i).comp_continuousOn h.continuousOn_W)

lemma IsSIRFlockSolution.continuousOn_I (h : IsSIRFlockSolution P W₀ x₀ W x) (i : Fin N) :
    ContinuousOn (fun s ↦ (W s i).I) (Ici 0) := by
  exact (continuous_fst.comp continuous_snd).comp_continuousOn
    ((continuous_apply i).comp_continuousOn h.continuousOn_W)

lemma IsSIRFlockSolution.continuousOn_R (h : IsSIRFlockSolution P W₀ x₀ W x) (i : Fin N) :
    ContinuousOn (fun s ↦ (W s i).R) (Ici 0) := by
  exact (continuous_snd.comp continuous_snd).comp_continuousOn
    ((continuous_apply i).comp_continuousOn h.continuousOn_W)

end SolutionAPI

/-! ### Section 3.3: Symptom Expression Vector and Confirmation Threshold -/

/-- Admissibility predicate for the time-independent symptom expression vector
`s = (s₁, …, s_N) ∈ [0, 1]^N` of Section 3.3. -/
def IsSymptomVector {N : ℕ} (s : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, s i ∈ Icc 0 1

/-- Definitional unfolding of `IsSymptomVector`. -/
lemma isSymptomVector_def {N : ℕ} (s : Fin N → ℝ) :
    IsSymptomVector s = ∀ i : Fin N, s i ∈ Icc 0 1 := by rfl

@[simp, grind =]
lemma isSymptomVector_iff {N : ℕ} {s : Fin N → ℝ} :
    IsSymptomVector s ↔ ∀ i : Fin N, s i ∈ Icc 0 1 := by rfl

/-- Confirmation decision rule of Section 3.3: particle `i` is confirmed as a
patient at epidemic state `W` under symptom expression vector `s` and decision threshold `c` iff
`c ≤ s_i * I_i`. -/
def IsConfirmedPatient {N : ℕ} (s : Fin N → ℝ) (c : ℝ) (W : Fin N → SIRCompartment)
    (i : Fin N) : Prop :=
  c ≤ s i * (W i).I

/-- Definitional unfolding of `IsConfirmedPatient`. -/
lemma isConfirmedPatient_def {N : ℕ} (s : Fin N → ℝ) (c : ℝ) (W : Fin N → SIRCompartment)
    (i : Fin N) : IsConfirmedPatient s c W i = (c ≤ s i * (W i).I) := by rfl

@[simp, grind =]
lemma isConfirmedPatient_iff {N : ℕ} {s : Fin N → ℝ} {c : ℝ} {W : Fin N → SIRCompartment}
    {i : Fin N} : IsConfirmedPatient s c W i ↔ c ≤ s i * (W i).I := by rfl

/-- Monotonicity in symptom expression: at any nonnegative infection level
`I_i ≥ 0`, higher symptom expression `s₁ i ≤ s₂ i` preserves confirmation. -/
lemma isConfirmedPatient_mono_symptom {N : ℕ} {s₁ s₂ : Fin N → ℝ} {c : ℝ}
    {W : Fin N → SIRCompartment} {i : Fin N} (hs : s₁ i ≤ s₂ i) (hI : 0 ≤ (W i).I)
    (h : IsConfirmedPatient s₁ c W i) : IsConfirmedPatient s₂ c W i := by
  exact h.trans (mul_le_mul_of_nonneg_right hs hI)

/-- Asymptotic non-confirmation: for any admissible symptom vector
`s ∈ [0, 1]^N` and positive confirmation threshold `c > 0`, if `I_i(t) → 0` and `I_i(t) ≥ 0`
eventually, then particle `i` is eventually below the confirmation threshold. -/
lemma eventually_not_isConfirmedPatient {N : ℕ} {s : Fin N → ℝ} (hs : IsSymptomVector s)
    {c : ℝ} (hc : 0 < c) {W : ℝ → Fin N → SIRCompartment} {i : Fin N}
    (hI_nn : ∀ᶠ t in atTop, 0 ≤ (W t i).I)
    (hI_lim : Tendsto (fun t ↦ (W t i).I) atTop (𝓝 0)) :
    ∀ᶠ t in atTop, ¬ IsConfirmedPatient s c (W t) i := by
  have hlt : ∀ᶠ t in atTop, (W t i).I < c := hI_lim.eventually (Iio_mem_nhds hc)
  filter_upwards [hI_nn, hlt] with t hnn ht
  rw [isConfirmedPatient_iff, not_le]
  have hs_le : s i ≤ 1 := (hs i).2
  exact (mul_le_of_le_one_left hnn hs_le).trans_lt ht

end Papers.arxiv_2110_15539

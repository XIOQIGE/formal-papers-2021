module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. M. B. Nascimento, "Multiple Phase
   Transitions for an Infinite System of Spiking Neurons", arXiv:2102.03416,
   https://arxiv.org/abs/2102.03416, DOI: https://doi.org/10.1007/s10955-022-02931-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03416.ProcessSurvival

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Weighting Functions, Generator Inequalities, and Clamped Finite-Box Process

This module defines the exponential horocycle weighting function $\nu_\rho$, the drift constants
$c_\rho$, $\phi_\gamma(\rho)$, $\phi_\gamma^{\mathrm{smooth}}(\rho)$, and $\rho_*$, establishes
the Markov generator drift inequalities (`\eqref{IL}`), and proves Lemma 2 (`\label{Lem2}`,
`\eqref{MI}`) for both general bounded-degree graphs at $\rho = 1$ and homogeneous trees
$\mathbb{T}_d$ ($d \ge 2$) for all $\rho > 0$.

## Main declarations

* `Papers.«arxiv-2102.03416».weightFun`, `Papers.«arxiv-2102.03416».nuRho`,
  `Papers.«arxiv-2102.03416».cRho`, `Papers.«arxiv-2102.03416».phiGamma`,
  `Papers.«arxiv-2102.03416».phiGammaSmooth`, `Papers.«arxiv-2102.03416».rhoStar`: weighting
  functions and critical drift functions.
* `Papers.«arxiv-2102.03416».neuronGenerator_totalPotential_le`,
  `Papers.«arxiv-2102.03416».neuronGenerator_nuRho_le`: generator drift inequalities `\eqref{IL}`.
* `Papers.«arxiv-2102.03416».integrable_totalPotential_neuronProcess`,
  `Papers.«arxiv-2102.03416».integral_totalPotential_neuronProcess_le`,
  `Papers.«arxiv-2102.03416».integrable_nuRho_neuronProcess`,
  `Papers.«arxiv-2102.03416».integral_nuRho_neuronProcess_le`: Lemma 2 (`\label{Lem2}`,
  `\eqref{MI}`), proved via a clamped finite-box Markov process and Fatou's lemma.

## Source correspondence

* `main.tex`: Section `\label{SEC3}` (`\eqref{wf}`,
  `\label{Lem2}`, `\eqref{MI}`, `\eqref{IL}`).

## Formalization notes

None (the Remark 1 counterexample and repair are proved in `Papers/arxiv-2102.03416/UpperBounds`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_03416

/-! ### Weighting functions and generator drift inequalities -/

section WeightingAndGenerator

/-- Linear vertex-weighted potential functional `ξ ↦ ∑_i ξ(i) * α(i)`. -/
def weightFun {V : Type*} (α : V → ℝ) (ξ : NeuronConfig V) : ℝ :=
  ξ.sum fun i n ↦ (n : ℝ) * α i

/-- Definitional expansion of `weightFun`. -/
theorem weightFun_def {V : Type*} (α : V → ℝ) (ξ : NeuronConfig V) :
    weightFun α ξ = ξ.sum fun i n ↦ (n : ℝ) * α i := by
  unfold weightFun; rfl

/-- `weightFun` vanishes at `0`. -/
@[simp]
theorem weightFun_zero {V : Type*} (α : V → ℝ) : weightFun α 0 = 0 := by
  simp [weightFun]

/-- `weightFun` on `Finsupp.single i n`. -/
@[simp]
theorem weightFun_single {V : Type*} (α : V → ℝ) (i : V) (n : ℕ) :
    weightFun α (Finsupp.single i n) = (n : ℝ) * α i := by
  rw [weightFun_def, Finsupp.sum_single_index (by simp)]

/-- Additivity of `weightFun`. -/
@[simp]
theorem weightFun_add {V : Type*} (α : V → ℝ) (ξ₁ ξ₂ : NeuronConfig V) :
    weightFun α (ξ₁ + ξ₂) = weightFun α ξ₁ + weightFun α ξ₂ := by
  rw [weightFun_def, weightFun_def, weightFun_def]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by push_cast; ring

/-- Nonnegativity of `weightFun` when `α ≥ 0`. -/
theorem weightFun_nonneg {V : Type*} {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) (ξ : NeuronConfig V) :
    0 ≤ weightFun α ξ :=
  Finsupp.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hα i)

/-- Sum of `weightFun` over any finite superset `S` of `ξ.support`. -/
theorem weightFun_eq_sum_of_support_subset {V : Type*} (α : V → ℝ) {ξ : NeuronConfig V}
    {S : Finset V} (hsupp : ξ.support ⊆ S) :
    weightFun α ξ = ∑ i ∈ S, (ξ i : ℝ) * α i := by
  rw [weightFun_def, Finsupp.sum]
  exact Finset.sum_subset hsupp fun i _ hi ↦ by
    simp [Finsupp.notMem_support_iff.mp hi]

/-- Monotonicity of `weightFun` when `α ≥ 0`. -/
theorem weightFun_mono {V : Type*} {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) {ξ₁ ξ₂ : NeuronConfig V}
    (h : ξ₁ ≤ ξ₂) : weightFun α ξ₁ ≤ weightFun α ξ₂ := by
  classical
  rw [weightFun_eq_sum_of_support_subset α (Finset.subset_union_left :
      ξ₁.support ⊆ ξ₁.support ∪ ξ₂.support),
    weightFun_eq_sum_of_support_subset α (Finset.subset_union_right :
      ξ₂.support ⊆ ξ₁.support ∪ ξ₂.support)]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h i)) (hα i)

/-- Uniform bound on `weightFun α ξ` when `ξ.support ⊆ W` and `∀ i, ξ i ≤ M`. -/
theorem weightFun_le_of_support_subset {V : Type*} {α : V → ℝ} (hα : ∀ i, 0 ≤ α i)
    {W : Finset V} {M : ℕ} {ξ : NeuronConfig V} (hsupp : ξ.support ⊆ W) (hM : ∀ i, ξ i ≤ M) :
    weightFun α ξ ≤ (M : ℝ) * ∑ i ∈ W, α i := by
  rw [weightFun_eq_sum_of_support_subset α hsupp, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM i)) (hα i)

/-- Every single-vertex contribution `(ξ i : ℝ) * α i` is bounded by `weightFun α ξ`. -/
theorem mul_apply_le_weightFun {V : Type*} {α : V → ℝ} (hα : ∀ i, 0 ≤ α i)
    (ξ : NeuronConfig V) (i : V) : (ξ i : ℝ) * α i ≤ weightFun α ξ := by
  by_cases hi : i ∈ ξ.support
  · exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hα j)) hi
  · simp [Finsupp.notMem_support_iff.mp hi, weightFun_nonneg hα ξ]

/-- Unit-weight `weightFun` equals `totalPotential`. -/
@[simp]
theorem weightFun_one {V : Type*} (ξ : NeuronConfig V) :
    weightFun (fun _ : V ↦ (1 : ℝ)) ξ = (totalPotential ξ : ℝ) := by
  simp [weightFun_def, totalPotential_def, Finsupp.sum]

/-- Exponential horocycle weighting function `ν_ρ(ξ) = ∑_{i ∈ V} ξ(i) * ρ^{l(i)}`. -/
def nuRho {d : ℕ} (hd : 2 ≤ d) (ρ : ℝ) (ξ : NeuronConfig (RegularTreeVertex d)) : ℝ :=
  ξ.sum fun i n ↦ (n : ℝ) * ρ ^ (treeLevel hd i)

/-- Definitional expansion of `nuRho`. -/
theorem nuRho_def {d : ℕ} (hd : 2 ≤ d) (ρ : ℝ) (ξ : NeuronConfig (RegularTreeVertex d)) :
    nuRho hd ρ ξ = ξ.sum fun i n ↦ (n : ℝ) * ρ ^ (treeLevel hd i) := by
  unfold nuRho; rfl

/-- `nuRho` is `weightFun` with horocycle weights `i ↦ ρ ^ (treeLevel hd i)`. -/
theorem nuRho_eq_weightFun {d : ℕ} (hd : 2 ≤ d) (ρ : ℝ)
    (ξ : NeuronConfig (RegularTreeVertex d)) :
    nuRho hd ρ ξ = weightFun (fun i ↦ ρ ^ (treeLevel hd i)) ξ := by
  unfold nuRho weightFun; rfl

/-- `nuRho hd ρ` is nonnegative whenever `0 ≤ ρ`. -/
theorem nuRho_nonneg {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ξ : NeuronConfig (RegularTreeVertex d)) : 0 ≤ nuRho hd ρ ξ :=
  weightFun_nonneg (fun i ↦ zpow_nonneg hρ (treeLevel hd i)) ξ

/-- At `ρ = 1`, `nuRho` equals `totalPotential`. -/
@[simp]
theorem nuRho_one {d : ℕ} (hd : 2 ≤ d) (ξ : NeuronConfig (RegularTreeVertex d)) :
    nuRho hd 1 ξ = (totalPotential ξ : ℝ) := by
  simp [nuRho_eq_weightFun]

/-- At the root single-neuron configuration `e_o`, `nuRho` equals `1`. -/
@[simp]
theorem nuRho_unitConfig_root {d : ℕ} (hd : 2 ≤ d) (ρ : ℝ) :
    nuRho hd ρ (unitConfig (regularTreeRoot d)) = 1 := by
  rw [nuRho_eq_weightFun, unitConfig_def, weightFun_single, treeLevel_root hd, zpow_zero]
  norm_num

/-- `nuRho hd ρ` is monotone in `ξ` whenever `0 ≤ ρ`. -/
theorem nuRho_mono {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {ξ₁ ξ₂ : NeuronConfig (RegularTreeVertex d)} (h : ξ₁ ≤ ξ₂) :
    nuRho hd ρ ξ₁ ≤ nuRho hd ρ ξ₂ :=
  weightFun_mono (fun i ↦ zpow_nonneg hρ (treeLevel hd i)) h

/-- Root occupation potential `ξ o` is bounded above by `nuRho hd ρ ξ` for `0 < ρ`. -/
theorem apply_le_nuRho_root {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : NeuronConfig (RegularTreeVertex d)) :
    (ξ (regularTreeRoot d) : ℝ) ≤ nuRho hd ρ ξ := by
  have h := mul_apply_le_weightFun (fun i ↦ zpow_nonneg hρ.le (treeLevel hd i)) ξ
    (regularTreeRoot d)
  rw [nuRho_eq_weightFun]
  simpa [treeLevel_root hd] using h

/-- Piecewise drift constant `c_ρ` (`λ` at `ρ = 1`, `w₁ ρ⁻¹ + w₂ (d - 1) ρ` for `ρ ≠ 1`). -/
def cRho {d : ℕ} (hd : 2 ≤ d) (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    (ρ : ℝ) : ℝ :=
  if ρ = 1 then (lambdaSup (regularTreeGraph d) w : ℝ)
  else (w1 hd w : ℝ) * ρ⁻¹ + (w2 hd w : ℝ) * ((d - 1 : ℕ) : ℝ) * ρ

/-- Definitional expansion of `cRho`. -/
theorem cRho_def {d : ℕ} (hd : 2 ≤ d) (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    (ρ : ℝ) :
    cRho hd w ρ = if ρ = 1 then (lambdaSup (regularTreeGraph d) w : ℝ)
      else (w1 hd w : ℝ) * ρ⁻¹ + (w2 hd w : ℝ) * ((d - 1 : ℕ) : ℝ) * ρ := by
  unfold cRho; rfl

/-- Evaluation of `cRho` at `ρ = 1`. -/
@[simp]
theorem cRho_one {d : ℕ} (hd : 2 ≤ d) (w : RegularTreeVertex d → RegularTreeVertex d → ℕ) :
    cRho hd w 1 = (lambdaSup (regularTreeGraph d) w : ℝ) := by
  simp [cRho]

/-- Evaluation of `cRho` for `ρ ≠ 1`. -/
theorem cRho_of_ne_one {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ) {ρ : ℝ} (hρ : ρ ≠ 1) :
    cRho hd w ρ = (w1 hd w : ℝ) * ρ⁻¹ + (w2 hd w : ℝ) * ((d - 1 : ℕ) : ℝ) * ρ := by
  simp [cRho, hρ]

/-- Piecewise exponential growth factor `φ_γ(ρ) = exp(c_ρ - 1 - γ)`. -/
def phiGamma {d : ℕ} (hd : 2 ≤ d) (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    (γ ρ : ℝ) : ℝ :=
  Real.exp (cRho hd w ρ - 1 - γ)

/-- Definitional expansion of `phiGamma`. -/
theorem phiGamma_def {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ) (γ ρ : ℝ) :
    phiGamma hd w γ ρ = Real.exp (cRho hd w ρ - 1 - γ) := by
  unfold phiGamma; rfl

/-- Positivity of `phiGamma`. -/
theorem phiGamma_pos {d : ℕ} (hd : 2 ≤ d) (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    (γ ρ : ℝ) : 0 < phiGamma hd w γ ρ := by
  rw [phiGamma_def]; exact Real.exp_pos _

/-- Smooth exponential growth factor `exp(w₁ ρ⁻¹ + w₂ (d - 1) ρ - 1 - γ)`. -/
def phiGammaSmooth {d : ℕ} (hd : 2 ≤ d) (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    (γ ρ : ℝ) : ℝ :=
  Real.exp ((w1 hd w : ℝ) * ρ⁻¹ + (w2 hd w : ℝ) * ((d - 1 : ℕ) : ℝ) * ρ - 1 - γ)

/-- Definitional expansion of `phiGammaSmooth`. -/
theorem phiGammaSmooth_def {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ) (γ ρ : ℝ) :
    phiGammaSmooth hd w γ ρ =
      Real.exp ((w1 hd w : ℝ) * ρ⁻¹ + (w2 hd w : ℝ) * ((d - 1 : ℕ) : ℝ) * ρ - 1 - γ) := by
  unfold phiGammaSmooth; rfl

/-- Optimal smooth weighting parameter `ρ_* = √(w₁ / (w₂ (d - 1)))`. -/
def rhoStar {d : ℕ} (hd : 2 ≤ d) (w : RegularTreeVertex d → RegularTreeVertex d → ℕ) : ℝ :=
  Real.sqrt ((w1 hd w : ℝ) / ((w2 hd w : ℝ) * ((d - 1 : ℕ) : ℝ)))

/-- Definitional expansion of `rhoStar`. -/
theorem rhoStar_def {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ) :
    rhoStar hd w = Real.sqrt ((w1 hd w : ℝ) / ((w2 hd w : ℝ) * ((d - 1 : ℕ) : ℝ))) := by
  unfold rhoStar; rfl

/-- Positivity of `rhoStar` for any valid weight matrix on `regularTreeGraph d` (`d ≥ 2`). -/
theorem rhoStar_pos {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] :
    0 < rhoStar hd w := by
  rw [rhoStar_def, Real.sqrt_pos]
  have hw1 : (1 : ℝ) ≤ w1 hd w := by exact_mod_cast one_le_w1 hd w
  have hw2 : (1 : ℝ) ≤ w2 hd w := by exact_mod_cast one_le_w2 hd w
  have hd1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
  positivity

private lemma weightFun_erase_add_single {V : Type*} (α : V → ℝ)
    (ξ : NeuronConfig V) (i : V) :
    weightFun α (ξ.erase i) + (ξ i : ℝ) * α i = weightFun α ξ := by
  classical
  have h : ξ.erase i + Finsupp.single i (ξ i) = ξ := Finsupp.erase_add_single i ξ
  conv_rhs => rw [← h, weightFun_add, weightFun_single]

private lemma weightFun_spikeJump_sub {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (α : V → ℝ) (i : V) {ξ : NeuronConfig V}
    (hi : 1 ≤ ξ i) :
    weightFun α (spikeJump G w i ξ) - weightFun α ξ =
      (∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j) - (ξ i : ℝ) * α i := by
  classical
  rw [spikeJump_def, ite_eq_left hi, weightFun_add]
  have herase : weightFun α (ξ.erase i) - weightFun α ξ = -(ξ i : ℝ) * α i := by
    linarith [weightFun_erase_add_single α ξ i]
  have hsum : weightFun α ((G.neighborFinset i).sum fun j ↦ Finsupp.single j (w i j)) =
      ∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j := by
    induction G.neighborFinset i using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, weightFun_add, weightFun_single, ih, Finset.sum_insert ha]
  linarith

private lemma weightFun_leakJump_sub {V : Type*} (α : V → ℝ)
    (i : V) {k : ℕ} {ξ : NeuronConfig V} (hk : k + 1 ≤ ξ i) :
    weightFun α (leakJump i k ξ) - weightFun α ξ = -α i := by
  classical
  have hle : Finsupp.single i 1 ≤ ξ := fun j ↦ by
    rw [Finsupp.single_apply]
    split_ifs with hji
    · subst hji; omega
    · exact Nat.zero_le _
  have hadd : leakJump i k ξ + Finsupp.single i 1 = ξ := by
    rw [leakJump_def, ite_eq_left hk]
    exact tsub_add_cancel_of_le hle
  have hwf := congrArg (weightFun α) hadd
  rw [weightFun_add, weightFun_single, Nat.cast_one, one_mul] at hwf
  linarith

/-- General generator drift inequality for any nonnegative vertex weight `α` satisfying the
weighted row-sum bound `∑ j ∈ N_i, w_{i → j} * α_j ≤ c * α_i`. -/
theorem neuronGenerator_weightFun_le {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) {c : ℝ}
    (hc : ∀ i, ∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j ≤ c * α i)
    (ξ : NeuronConfig V) :
    neuronGenerator G w γ (weightFun α) ξ ≤ (c - 1 - γ) * weightFun α ξ := by
  rw [neuronGenerator_def]
  have hsp : ∑ i ∈ ξ.support, (weightFun α (spikeJump G w i ξ) - weightFun α ξ) ≤
      (c - 1) * weightFun α ξ := by
    have hterm : ∀ i ∈ ξ.support,
        weightFun α (spikeJump G w i ξ) - weightFun α ξ ≤
          (c - 1) * ((ξ i : ℝ) * α i) := by
      intro i hi
      have hpos : 1 ≤ ξ i :=
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
      rw [weightFun_spikeJump_sub G w α i hpos]
      have hsum_nn : 0 ≤ ∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hα j)
      have h1 : (1 : ℝ) ≤ (ξ i : ℝ) := by exact_mod_cast hpos
      have hstep1 : ∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j ≤ (ξ i : ℝ) * (c * α i) :=
        calc ∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j
            ≤ 1 * (∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j) := by rw [one_mul]
          _ ≤ (ξ i : ℝ) * (∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j) :=
              mul_le_mul_of_nonneg_right h1 hsum_nn
          _ ≤ (ξ i : ℝ) * (c * α i) := mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _)
      linarith
    calc ∑ i ∈ ξ.support, (weightFun α (spikeJump G w i ξ) - weightFun α ξ)
        ≤ ∑ i ∈ ξ.support, (c - 1) * ((ξ i : ℝ) * α i) := Finset.sum_le_sum hterm
      _ = (c - 1) * weightFun α ξ := by
          rw [← Finset.mul_sum, weightFun_eq_sum_of_support_subset α Subset.rfl]
  have hlk : ∑ i ∈ ξ.support, (ξ i : ℝ) * (weightFun α (leakJump i 0 ξ) - weightFun α ξ) =
      -weightFun α ξ := by
    have hterm : ∀ i ∈ ξ.support,
        (ξ i : ℝ) * (weightFun α (leakJump i 0 ξ) - weightFun α ξ) =
          -((ξ i : ℝ) * α i) := by
      intro i hi
      have hpos : 1 ≤ ξ i :=
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
      rw [weightFun_leakJump_sub α i hpos]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
      ← weightFun_eq_sum_of_support_subset α Subset.rfl]
  rw [hlk]
  linarith

/-- Generator inequality for `totalPotential` on any bounded-degree graph with a valid weight
matrix: `L(|ξ|) ≤ (λ - 1 - γ) |ξ|`. -/
theorem neuronGenerator_totalPotential_le {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (γ : ℝ)
    (ξ : NeuronConfig V) :
    neuronGenerator G w γ (fun ζ ↦ (totalPotential ζ : ℝ)) ξ ≤
      ((lambdaSup G w : ℝ) - 1 - γ) * (totalPotential ξ : ℝ) := by
  have hfun : (fun ζ : NeuronConfig V ↦ (totalPotential ζ : ℝ)) =
      weightFun fun _ ↦ (1 : ℝ) := funext fun ζ ↦ (weightFun_one ζ).symm
  rw [hfun, ← weightFun_one ξ]
  refine neuronGenerator_weightFun_le G w γ (fun _ ↦ zero_le_one) (fun i ↦ ?_) ξ
  simpa using (show (∑ j ∈ G.neighborFinset i, w i j : ℝ) ≤ lambdaSup G w by
    exact_mod_cast sum_neighborFinset_le_lambdaSup (G := G) (w := w) i)

/-- Row-sum horocycle weighting bound `∑_{j ∈ N_i} w_{i → j} ρ^{l(j)} ≤ c_ρ ρ^{l(i)}` on `𝕋_d`. -/
theorem rowSum_zpow_le_cRho {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] {ρ : ℝ} (hρ : 0 < ρ)
    (i : RegularTreeVertex d) :
    ∑ j ∈ (regularTreeGraph d).neighborFinset i, (w i j : ℝ) * ρ ^ (treeLevel hd j) ≤
      cRho hd w ρ * ρ ^ (treeLevel hd i) := by
  by_cases h1 : ρ = 1
  · subst h1
    simp only [one_zpow, mul_one, cRho_one]
    exact_mod_cast sum_neighborFinset_le_lambdaSup (G := regularTreeGraph d) (w := w) i
  · rw [cRho_of_ne_one hd w h1, neighborFinset_regularTreeGraph_eq hd i,
      Finset.sum_insert (treeParent_notMem_childrenFinset hd i)]
    have hpar : (w i (treeParent hd i) : ℝ) * ρ ^ (treeLevel hd (treeParent hd i)) ≤
        (w1 hd w : ℝ) * ρ⁻¹ * ρ ^ (treeLevel hd i) := by
      rw [treeLevel_treeParent hd i, zpow_sub₀ hρ.ne', zpow_one]
      have hw : (w i (treeParent hd i) : ℝ) ≤ (w1 hd w : ℝ) := by
        exact_mod_cast le_w1 hd (treeLevel_treeParent hd i)
      have hfac : 0 ≤ ρ ^ (treeLevel hd i) * ρ⁻¹ :=
        mul_nonneg (zpow_nonneg hρ.le _) (inv_nonneg.mpr hρ.le)
      calc (w i (treeParent hd i) : ℝ) * (ρ ^ (treeLevel hd i) / ρ)
          = (w i (treeParent hd i) : ℝ) * (ρ ^ (treeLevel hd i) * ρ⁻¹) := by rw [div_eq_mul_inv]
        _ ≤ (w1 hd w : ℝ) * (ρ ^ (treeLevel hd i) * ρ⁻¹) := mul_le_mul_of_nonneg_right hw hfac
        _ = (w1 hd w : ℝ) * ρ⁻¹ * ρ ^ (treeLevel hd i) := by ring
    have hch : ∑ j ∈ childrenFinset_treeLevel hd i, (w i j : ℝ) * ρ ^ (treeLevel hd j) ≤
        (w2 hd w : ℝ) * ((d - 1 : ℕ) : ℝ) * ρ * ρ ^ (treeLevel hd i) := by
      have hterm : ∀ j ∈ childrenFinset_treeLevel hd i,
          (w i j : ℝ) * ρ ^ (treeLevel hd j) ≤ (w2 hd w : ℝ) * (ρ * ρ ^ (treeLevel hd i)) := by
        intro j hj
        have hlev := ((mem_childrenFinset_treeLevel hd).mp hj).2
        rw [hlev, zpow_add₀ hρ.ne', zpow_one]
        have hw : (w i j : ℝ) ≤ (w2 hd w : ℝ) := by exact_mod_cast le_w2 hd hlev
        have hfac : 0 ≤ ρ * ρ ^ (treeLevel hd i) := mul_nonneg hρ.le (zpow_nonneg hρ.le _)
        calc (w i j : ℝ) * (ρ ^ (treeLevel hd i) * ρ)
            = (w i j : ℝ) * (ρ * ρ ^ (treeLevel hd i)) := by ring
          _ ≤ (w2 hd w : ℝ) * (ρ * ρ ^ (treeLevel hd i)) := mul_le_mul_of_nonneg_right hw hfac
      calc ∑ j ∈ childrenFinset_treeLevel hd i, (w i j : ℝ) * ρ ^ (treeLevel hd j)
          ≤ ∑ _j ∈ childrenFinset_treeLevel hd i,
              (w2 hd w : ℝ) * (ρ * ρ ^ (treeLevel hd i)) := Finset.sum_le_sum hterm
        _ = ((childrenFinset_treeLevel hd i).card : ℝ) *
              ((w2 hd w : ℝ) * (ρ * ρ ^ (treeLevel hd i))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (w2 hd w : ℝ) * ((d - 1 : ℕ) : ℝ) * ρ * ρ ^ (treeLevel hd i) := by
            rw [card_childrenFinset_treeLevel hd i]; ring
    linarith

/-- Generator inequality `\eqref{IL}` for `nuRho` on the homogeneous tree `regularTreeGraph d`
(`d ≥ 2`, `ρ > 0`): `L ν_ρ(ξ) ≤ (c_ρ - 1 - γ) ν_ρ(ξ)`. -/
theorem neuronGenerator_nuRho_le {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : NeuronConfig (RegularTreeVertex d)) :
    neuronGenerator (regularTreeGraph d) w γ (nuRho hd ρ) ξ ≤
      (cRho hd w ρ - 1 - γ) * nuRho hd ρ ξ :=
  neuronGenerator_weightFun_le (regularTreeGraph d) w γ
    (fun i ↦ zpow_nonneg hρ.le (treeLevel hd i)) (rowSum_zpow_le_cRho hd w hρ) ξ

end WeightingAndGenerator

/-! ### Clamped finite-box process and Lemma 2 (`\label{Lem2}`, `\eqref{MI}`) -/

section ClampedBoxAndLemma2

/-- Auxiliary clamped-box API for Lemma 2. -/
def IsBoxBounded {V : Type*} (W : Finset V) (M : ℕ) (ξ : NeuronConfig V) : Prop :=
  ξ.support ⊆ W ∧ ∀ i : V, ξ i ≤ M

/-- Definitional characterization of `IsBoxBounded`. -/
theorem isBoxBounded_iff {V : Type*} {W : Finset V} {M : ℕ} {ξ : NeuronConfig V} :
    IsBoxBounded W M ξ ↔ ξ.support ⊆ W ∧ ∀ i : V, ξ i ≤ M := by
  unfold IsBoxBounded; rfl

/-- Auxiliary clamped-box API for Lemma 2. -/
def spikeJumpClamp {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (W : Finset V) (M : ℕ) (i : V) (ξ : NeuronConfig V) : NeuronConfig V :=
  if i ∈ W ∧ 1 ≤ ξ i then
    Finsupp.onFinset (ξ.support ∪ W)
      (fun j ↦ if j = i then 0
        else if j ∈ W ∩ G.neighborFinset i then min M (ξ j + w i j) else ξ j)
      (fun j hj ↦ by
        by_contra hnot
        have hj0 : ξ j = 0 :=
          Finsupp.notMem_support_iff.mp fun h ↦ hnot (Finset.mem_union_left _ h)
        have hjW : j ∉ W := fun h ↦ hnot (Finset.mem_union_right _ h)
        split_ifs at hj with hji hmem
        · exact hj rfl
        · exact hjW (Finset.mem_inter.mp hmem).1
        · exact hj hj0)
  else ξ

/-- Auxiliary clamped-box API for Lemma 2. -/
theorem spikeJumpClamp_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (W : Finset V) (M : ℕ) (i j : V)
    (ξ : NeuronConfig V) :
    spikeJumpClamp G w W M i ξ j =
      if i ∈ W ∧ 1 ≤ ξ i then
        if j = i then 0
        else if j ∈ W ∩ G.neighborFinset i then min M (ξ j + w i j) else ξ j
      else ξ j := by
  by_cases hcond : i ∈ W ∧ 1 ≤ ξ i
  · simp [spikeJumpClamp, hcond]
  · simp [spikeJumpClamp, hcond]

/-- Auxiliary clamped-box API for Lemma 2. -/
theorem isBoxBounded_spikeJumpClamp {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) {W : Finset V} {M : ℕ} (i : V) {ξ : NeuronConfig V}
    (hξ : IsBoxBounded W M ξ) :
    IsBoxBounded W M (spikeJumpClamp G w W M i ξ) := by
  refine ⟨fun j hj ↦ ?_, fun j ↦ ?_⟩
  · rw [Finsupp.mem_support_iff, spikeJumpClamp_apply] at hj
    by_contra hjW
    have hj0 : ξ j = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hjW (hξ.1 h)
    split_ifs at hj with _ _ hmem
    · exact hj rfl
    · exact hjW (Finset.mem_inter.mp hmem).1
    · exact hj hj0
    · exact hj hj0
  · rw [spikeJumpClamp_apply]
    split_ifs
    · exact Nat.zero_le _
    · exact min_le_left _ _
    · exact hξ.2 j
    · exact hξ.2 j

/-- Auxiliary clamped-box API for Lemma 2. -/
theorem isBoxBounded_leakJump {V : Type*} {W : Finset V} {M : ℕ}
    (i : V) (k : ℕ) {ξ : NeuronConfig V} (hξ : IsBoxBounded W M ξ) :
    IsBoxBounded W M (leakJump i k ξ) :=
  ⟨(support_leakJump_subset i k ξ).trans hξ.1, fun j ↦ (leakJump_le i k ξ j).trans (hξ.2 j)⟩

/-- Auxiliary clamped-box API for Lemma 2. -/
theorem spikeJumpClamp_eq_spikeJumpOn {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (W : Finset V) {M : ℕ}
    (i : V) {ξ : NeuronConfig V} (hM : totalPotential ξ + lambdaSup G w ≤ M) :
    spikeJumpClamp G w W M i ξ = spikeJumpOn G w W i ξ := by
  ext j
  rw [spikeJumpClamp_apply, spikeJumpOn_apply]
  by_cases hc : i ∈ W ∧ 1 ≤ ξ i
  · simp only [hc, and_self, ↓reduceIte]
    split_ifs with hji hmem
    · rfl
    · have hle : ξ j + w i j ≤ M :=
        (Nat.add_le_add (apply_le_totalPotential ξ j) (le_lambdaSup i j)).trans hM
      exact min_eq_right hle
    · rfl
  · simp [hc]

/-- Auxiliary clamped-box API for Lemma 2. -/
def clampedBoxLeakEvents {V : Type*} [DecidableEq V] (γ : ℝ) (W : Finset V) (M : ℕ)
    (ω : NeuronClockSample V) (t : ℝ) : Finset (NeuronClockIndex V × ℕ) :=
  @Finset.filter _ (fun p ↦ 0 < clockArrivalTime γ ω p ∧ clockArrivalTime γ ω p ≤ t)
    (Classical.decPred _)
    (W.biUnion fun i ↦
      (Finset.range M).biUnion fun k ↦
        (Finset.range (renewalCountNat streamCoord (γ * t).toNNReal (ω (.inr (i, k))))).image
          fun n ↦ (Sum.inr (i, k), n))

/-- Auxiliary clamped-box API for Lemma 2. -/
theorem mem_clampedBoxLeakEvents_iff {V : Type*} [DecidableEq V] {γ : ℝ} {W : Finset V}
    {M : ℕ} {ω : NeuronClockSample V} {t : ℝ} {p : NeuronClockIndex V × ℕ} :
    p ∈ clampedBoxLeakEvents γ W M ω t ↔
      ∃ i ∈ W, ∃ k < M,
        ∃ n < renewalCountNat streamCoord (γ * t).toNNReal (ω (.inr (i, k))),
          p = (.inr (i, k), n) ∧ 0 < streamArrival γ n (ω (.inr (i, k))) ∧
            streamArrival γ n (ω (.inr (i, k))) ≤ t := by
  simp only [clampedBoxLeakEvents, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨i, hi, k, hk, n, hn, rfl⟩, h0, ht⟩; exact ⟨i, hi, k, hk, n, hn, rfl, h0, ht⟩
  · rintro ⟨i, hi, k, hk, n, hn, rfl, h0, ht⟩; exact ⟨⟨i, hi, k, hk, n, hn, rfl⟩, h0, ht⟩

/-- Auxiliary clamped-box API for Lemma 2. -/
theorem clampedBoxLeakEvents_eq_empty_of_nonpos {V : Type*} [DecidableEq V] (γ : ℝ)
    (W : Finset V) (M : ℕ) (ω : NeuronClockSample V) {t : ℝ} (ht : t ≤ 0) :
    clampedBoxLeakEvents γ W M ω t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨_, _, _, _, _, _, _, h0, hle⟩ := mem_clampedBoxLeakEvents_iff.mp hp
  linarith

/-- Auxiliary clamped-box API for Lemma 2. -/
theorem clampedBoxLeakEvents_eq_empty_of_nonpos_gamma {V : Type*} [DecidableEq V] {γ : ℝ}
    (hγ : γ ≤ 0) (W : Finset V) (M : ℕ) (ω : NeuronClockSample V) (t : ℝ) :
    clampedBoxLeakEvents γ W M ω t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨_, _, _, _, _, _, _, h0, _⟩ := mem_clampedBoxLeakEvents_iff.mp hp
  rw [streamArrival_def, ite_eq_right (not_lt.mpr hγ)] at h0
  linarith

/-- Auxiliary clamped-box API for Lemma 2. -/
def applyClampedBoxEvent {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (W : Finset V) (M : ℕ) (ξ : NeuronConfig V)
    (p : NeuronClockIndex V × ℕ) : NeuronConfig V :=
  match p.1 with
  | .inl i => spikeJumpClamp G w W M i ξ
  | .inr (i, k) => leakJump i k ξ

/-- Auxiliary clamped-box API for Lemma 2. -/
@[simp]
theorem applyClampedBoxEvent_inl {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (W : Finset V) (M : ℕ) (ξ : NeuronConfig V)
    (i : V) (n : ℕ) :
    applyClampedBoxEvent G w W M ξ (.inl i, n) = spikeJumpClamp G w W M i ξ := by
  unfold applyClampedBoxEvent; rfl

/-- Auxiliary clamped-box API for Lemma 2. -/
@[simp]
theorem applyClampedBoxEvent_inr {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (W : Finset V) (M : ℕ) (ξ : NeuronConfig V)
    (i : V) (k n : ℕ) :
    applyClampedBoxEvent G w W M ξ (.inr (i, k), n) = leakJump i k ξ := by
  unfold applyClampedBoxEvent; rfl

/-- Auxiliary clamped-box API for Lemma 2. -/
def clampedBoxProcess {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (γ : ℝ) (W : Finset V) (M : ℕ) (η : NeuronConfig V)
    (ω : NeuronClockSample V) (t : ℝ) : NeuronConfig V :=
  let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
  let evs := (boxSpikeEvents W ω t ∪ clampedBoxLeakEvents γ W M ω t).sort (· ≤ ·)
  evs.foldl (applyClampedBoxEvent G w W M) η

/-- Definitional expansion of `clampedBoxProcess`. -/
theorem clampedBoxProcess_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (γ : ℝ) (W : Finset V) (M : ℕ) (η : NeuronConfig V)
    (ω : NeuronClockSample V) (t : ℝ) :
    clampedBoxProcess G w γ W M η ω t =
      let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
      ((boxSpikeEvents W ω t ∪ clampedBoxLeakEvents γ W M ω t).sort (· ≤ ·)).foldl
        (applyClampedBoxEvent G w W M) η := by
  unfold clampedBoxProcess; rfl

/-- Auxiliary clamped-box API for Lemma 2. -/
theorem clampedBoxProcess_of_nonpos {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (W : Finset V) (M : ℕ) (η : NeuronConfig V)
    (ω : NeuronClockSample V) {t : ℝ} (ht : t ≤ 0) :
    clampedBoxProcess G w γ W M η ω t = η := by
  simp [clampedBoxProcess, boxSpikeEvents_eq_empty_of_nonpos W ω ht,
    clampedBoxLeakEvents_eq_empty_of_nonpos γ W M ω ht]

/-- Auxiliary clamped-box API for Lemma 2. -/
theorem isBoxBounded_clampedBoxProcess {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) {W : Finset V} {M : ℕ} {η : NeuronConfig V}
    (hη : IsBoxBounded W M η) (ω : NeuronClockSample V) (t : ℝ) :
    IsBoxBounded W M (clampedBoxProcess G w γ W M η ω t) := by
  dsimp only [clampedBoxProcess]
  have hfold : ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ : NeuronConfig V),
      IsBoxBounded W M ξ → IsBoxBounded W M (l.foldl (applyClampedBoxEvent G w W M) ξ) := by
    intro l
    induction l with
    | nil => exact fun _ h ↦ h
    | cons p l ih =>
      intro ξ hξ
      apply ih
      rcases p with ⟨c, n⟩
      rcases c with i | ⟨i, k⟩
      · exact isBoxBounded_spikeJumpClamp G w i hξ
      · exact isBoxBounded_leakJump i k hξ
  exact hfold _ η hη

/-- Auxiliary clamped-box API for Lemma 2. -/
theorem weightFun_clampedBoxProcess_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) {α : V → ℝ} (hα : ∀ i, 0 ≤ α i)
    {W : Finset V} {M : ℕ} {η : NeuronConfig V} (hη : IsBoxBounded W M η)
    (ω : NeuronClockSample V) (t : ℝ) :
    weightFun α (clampedBoxProcess G w γ W M η ω t) ≤ (M : ℝ) * ∑ i ∈ W, α i :=
  have hb := isBoxBounded_clampedBoxProcess G w γ hη ω t
  weightFun_le_of_support_subset hα hb.1 hb.2

private lemma measurableSet_neuronEventKey_le' {V : Type*} (γ : ℝ)
    (p q : NeuronClockIndex V × ℕ) :
    MeasurableSet {ω : NeuronClockSample V |
      let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
      p ≤ q} := by
  let tag : NeuronClockIndex V × ℕ → Bool ×ₗ (V ×ₗ (ℕ ×ₗ ℕ))
    | (.inl i, n) => toLex (false, toLex (i, toLex (0, n)))
    | (.inr (i, k), n) => toLex (true, toLex (i, toLex (k, n)))
  have hle_iff (ω : NeuronClockSample V) :
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω; p ≤ q) ↔
        clockArrivalTime γ ω p < clockArrivalTime γ ω q ∨
          (clockArrivalTime γ ω p = clockArrivalTime γ ω q ∧
            let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
            tag p ≤ tag q) := by
    let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
    change neuronEventKey γ ω p ≤ neuronEventKey γ ω q ↔ _
    have hkey (r : NeuronClockIndex V × ℕ) :
        neuronEventKey γ ω r = toLex (clockArrivalTime γ ω r, tag r) := by
      rcases r with ⟨c, n⟩; rcases c with i | ⟨i, k⟩ <;> rfl
    rw [hkey p, hkey q]
    exact Prod.Lex.toLex_le_toLex
  have hmeas_arr (r : NeuronClockIndex V × ℕ) :
      Measurable fun ω : NeuronClockSample V ↦ clockArrivalTime γ ω r := by
    rcases r with ⟨c, n⟩
    rcases c with i | ⟨i, k⟩
    · exact (measurable_streamArrival 1 n).comp (measurable_pi_apply (Sum.inl i))
    · exact (measurable_streamArrival γ n).comp (measurable_pi_apply (Sum.inr (i, k)))
  have heq : {ω : NeuronClockSample V |
      let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω; p ≤ q} =
      {ω | clockArrivalTime γ ω p < clockArrivalTime γ ω q} ∪
        ({ω | clockArrivalTime γ ω p = clockArrivalTime γ ω q} ∩
          {ω | let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
               tag p ≤ tag q}) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]; exact hle_iff ω
  exact (congrArg MeasurableSet heq).mpr ((measurableSet_lt (hmeas_arr p) (hmeas_arr q)).union
    ((measurableSet_eq_fun (hmeas_arr p) (hmeas_arr q)).inter (MeasurableSet.const _)))

private lemma measurableSet_mem_boxSpikeEvents' {V : Type*} [DecidableEq V] (W : Finset V)
    (t : ℝ) (i : ↥W) (n : ℕ) :
    MeasurableSet {ω : NeuronClockSample V | (.inl i.1, n) ∈ boxSpikeEvents W ω t} := by
  have heq : {ω : NeuronClockSample V | (.inl i.1, n) ∈ boxSpikeEvents W ω t} =
      {ω | n < renewalCountNat streamCoord t.toNNReal (ω (.inl i.1))} ∩
        {ω | 0 < streamArrival 1 n (ω (.inl i.1))} ∩
        {ω | streamArrival 1 n (ω (.inl i.1)) ≤ t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_boxSpikeEvents_iff, Set.mem_inter_iff]
    constructor
    · rintro ⟨j, _, m, hm, hEq, h0, hle⟩
      have h1 : j = i.1 := (Sum.inl.inj (Prod.mk.inj hEq).1).symm
      have h2 : m = n := (Prod.mk.inj hEq).2.symm
      subst h1; subst h2; exact ⟨⟨hm, h0⟩, hle⟩
    · rintro ⟨⟨hm, h0⟩, hle⟩
      exact ⟨i.1, i.2, n, hm, rfl, h0, hle⟩
  rw [heq]
  have hrc : Measurable fun ω : NeuronClockSample V ↦
      renewalCountNat streamCoord t.toNNReal (ω (.inl i.1)) :=
    (measurable_renewalCountNat measurable_streamCoord t.toNNReal).comp
      (measurable_pi_apply (Sum.inl i.1))
  have har : Measurable fun ω : NeuronClockSample V ↦ streamArrival 1 n (ω (.inl i.1)) :=
    (measurable_streamArrival 1 n).comp (measurable_pi_apply (Sum.inl i.1))
  exact ((measurableSet_lt measurable_const hrc).inter
    (measurableSet_lt measurable_const har)).inter (measurableSet_le har measurable_const)

private lemma measurableSet_mem_clampedBoxLeakEvents {V : Type*} [DecidableEq V] (γ : ℝ)
    (W : Finset V) (M : ℕ) (t : ℝ) (i : ↥W) (k n : ℕ) :
    MeasurableSet {ω : NeuronClockSample V |
      (.inr (i.1, k), n) ∈ clampedBoxLeakEvents γ W M ω t} := by
  by_cases hk : k < M
  · have heq : {ω : NeuronClockSample V |
        (.inr (i.1, k), n) ∈ clampedBoxLeakEvents γ W M ω t} =
        {ω | n < renewalCountNat streamCoord (γ * t).toNNReal (ω (.inr (i.1, k)))} ∩
          {ω | 0 < streamArrival γ n (ω (.inr (i.1, k)))} ∩
          {ω | streamArrival γ n (ω (.inr (i.1, k))) ≤ t} := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_clampedBoxLeakEvents_iff, Set.mem_inter_iff]
      constructor
      · rintro ⟨j, _, k', _, m, hm, hEq, h0, hle⟩
        have h1 : (j, k') = (i.1, k) := (Sum.inr.inj (Prod.mk.inj hEq).1).symm
        have h2 : m = n := (Prod.mk.inj hEq).2.symm
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; subst h2; exact ⟨⟨hm, h0⟩, hle⟩
      · rintro ⟨⟨hm, h0⟩, hle⟩
        exact ⟨i.1, i.2, k, hk, n, hm, rfl, h0, hle⟩
    rw [heq]
    have hrc : Measurable fun ω : NeuronClockSample V ↦
        renewalCountNat streamCoord (γ * t).toNNReal (ω (.inr (i.1, k))) :=
      (measurable_renewalCountNat measurable_streamCoord (γ * t).toNNReal).comp
        (measurable_pi_apply (Sum.inr (i.1, k)))
    have har : Measurable fun ω : NeuronClockSample V ↦
        streamArrival γ n (ω (.inr (i.1, k))) :=
      (measurable_streamArrival γ n).comp (measurable_pi_apply (Sum.inr (i.1, k)))
    exact ((measurableSet_lt measurable_const hrc).inter
      (measurableSet_lt measurable_const har)).inter (measurableSet_le har measurable_const)
  · have hempty : {ω : NeuronClockSample V |
        (.inr (i.1, k), n) ∈ clampedBoxLeakEvents γ W M ω t} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, mem_clampedBoxLeakEvents_iff, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨_, _, k', hk', _, _, hEq, _⟩
      have h1 : k' = k := (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj hEq).1)).2.symm
      omega
    rw [hempty]; exact MeasurableSet.empty

private lemma exists_list_map_eq' {α β : Type*} (f : α → β) :
    ∀ s : List β, (∀ p ∈ s, ∃ c : α, f c = p) → ∃ l : List α, l.map f = s
  | [], _ => ⟨[], rfl⟩
  | p :: ps, h => by
    obtain ⟨c, hc⟩ := h p List.mem_cons_self
    obtain ⟨l', hl'⟩ := exists_list_map_eq' f ps fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    exact ⟨c :: l', by simp [hc, hl']⟩

private lemma measurableSet_list_biInter' {α β : Type*} [MeasurableSpace α]
    (s : List β) (P : β → Set α) (hP : ∀ b ∈ s, MeasurableSet (P b)) :
    MeasurableSet (⋂ b ∈ s, P b) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have heq : (⋂ b ∈ (a :: s), P b) = P a ∩ ⋂ b ∈ s, P b := by ext x; simp
    rw [heq]
    exact (hP a List.mem_cons_self).inter (ih fun b hb ↦ hP b (List.mem_cons_of_mem _ hb))

private lemma sort_eq_map_of_list' {α β : Type*} (lo : LinearOrder β)
    (E : Finset β) (f : α → β) (hf : Function.Injective f) (l : List α)
    (hnd : l.Nodup) (hin : ∀ c ∈ l, f c ∈ E) (hout : ∀ p ∈ E, ∃ c ∈ l, f c = p)
    (hpair : l.Pairwise fun c₁ c₂ ↦ f c₁ ≤ f c₂) :
    E.sort (· ≤ ·) = l.map f := by
  classical
  have hnd' : (l.map f).Nodup := hnd.map hf
  have hpair' : (l.map f).Pairwise (· ≤ ·) := List.pairwise_map.mpr hpair
  have hto : (l.map f).toFinset = E := by
    ext p; simp only [List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨c, hc, hfc⟩ ↦ hfc ▸ hin c hc, hout p⟩
  rw [← hto]
  exact (List.toFinset_sort (· ≤ ·) hnd').mpr hpair'

private lemma measurableSet_eq_clampedBoxProcess {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (W : Finset V) (M : ℕ) (η : NeuronConfig V)
    (t : ℝ) (ξ : NeuronConfig V) :
    MeasurableSet {ω : NeuronClockSample V | clampedBoxProcess G w γ W M η ω t = ξ} := by
  let C := (↥W × ℕ) ⊕ (↥W × ℕ × ℕ)
  let _ : Countable C := inferInstance
  let _ : Countable (List C) := inferInstance
  let toEv : C → NeuronClockIndex V × ℕ
    | .inl (i, n) => (.inl i.1, n)
    | .inr (i, k, n) => (.inr (i.1, k), n)
  have htoEv_inj : Function.Injective toEv := by
    intro a b h
    rcases a with ⟨i₁, n₁⟩ | ⟨i₁, k₁, n₁⟩ <;> rcases b with ⟨i₂, n₂⟩ | ⟨i₂, k₂, n₂⟩
    · simp only [toEv, Sum.inl.injEq, Prod.mk.injEq, Subtype.coe_inj] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    · simp only [toEv, Prod.mk.injEq, reduceCtorEq, false_and] at h
    · simp only [toEv, Prod.mk.injEq, reduceCtorEq, false_and] at h
    · simp only [toEv, Sum.inr.injEq, Prod.mk.injEq, Subtype.coe_inj] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
  let E (ω : NeuronClockSample V) := boxSpikeEvents W ω t ∪ clampedBoxLeakEvents γ W M ω t
  let SortMatch (l : List C) : Set (NeuronClockSample V) :=
    {ω | l.Nodup ∧ (∀ c ∈ l, toEv c ∈ E ω) ∧ (∀ c : C, toEv c ∈ E ω → c ∈ l) ∧
      l.Pairwise fun c₁ c₂ ↦
        let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
        toEv c₁ ≤ toEv c₂}
  have hSortMatch_meas (l : List C) : MeasurableSet (SortMatch l) := by
    have hmem_meas (c : C) : MeasurableSet {ω : NeuronClockSample V | toEv c ∈ E ω} := by
      rcases c with ⟨i, n⟩ | ⟨i, k, n⟩
      · have : {ω | toEv (.inl (i, n)) ∈ E ω} = {ω | (.inl i.1, n) ∈ boxSpikeEvents W ω t} := by
          ext ω; simp only [Set.mem_ofPred_eq, E, Finset.mem_union, toEv]
          constructor
          · intro h
            rcases h with hS | hL
            · exact hS
            · obtain ⟨_, _, _, _, _, _, hEq, _⟩ := mem_clampedBoxLeakEvents_iff.mp hL
              cases hEq
          · exact Or.inl
        rw [this]; exact measurableSet_mem_boxSpikeEvents' W t i n
      · have : {ω | toEv (.inr (i, k, n)) ∈ E ω} =
            {ω | (.inr (i.1, k), n) ∈ clampedBoxLeakEvents γ W M ω t} := by
          ext ω; simp only [Set.mem_ofPred_eq, E, Finset.mem_union, toEv]
          constructor
          · intro h
            rcases h with hS | hL
            · obtain ⟨_, _, _, _, hEq, _⟩ := mem_boxSpikeEvents_iff.mp hS
              cases hEq
            · exact hL
          · exact Or.inr
        rw [this]; exact measurableSet_mem_clampedBoxLeakEvents γ W M t i k n
    have hpair_meas : MeasurableSet {ω : NeuronClockSample V |
        l.Pairwise fun c₁ c₂ ↦
          let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
          toEv c₁ ≤ toEv c₂} := by
      induction l with
      | nil => simp
      | cons a l' ih =>
        have : {ω : NeuronClockSample V |
            (a :: l').Pairwise fun c₁ c₂ ↦
              let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
              toEv c₁ ≤ toEv c₂} =
            (⋂ b ∈ l', {ω |
              let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
              toEv a ≤ toEv b}) ∩
            {ω | l'.Pairwise fun c₁ c₂ ↦
              let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
              toEv c₁ ≤ toEv c₂} := by
          ext ω; simp only [Set.mem_ofPred_eq, List.pairwise_cons, Set.mem_inter_iff,
            Set.mem_iInter]
        rw [this]
        exact (measurableSet_list_biInter' l' _ fun b _ ↦
          measurableSet_neuronEventKey_le' γ (toEv a) (toEv b)).inter ih
    have heq : SortMatch l =
        {ω | l.Nodup} ∩ (⋂ c ∈ l, {ω | toEv c ∈ E ω}) ∩
          (⋂ c : C, {ω | toEv c ∈ E ω → c ∈ l}) ∩
          {ω | l.Pairwise fun c₁ c₂ ↦
            let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
            toEv c₁ ≤ toEv c₂} := by
      ext ω; simp [SortMatch, and_assoc]
    rw [heq]
    refine (((MeasurableSet.const _).inter
      (measurableSet_list_biInter' l _ fun c _ ↦ hmem_meas c)).inter
      (MeasurableSet.iInter fun c ↦ ?_)).inter hpair_meas
    by_cases hcl : c ∈ l
    · have : {ω : NeuronClockSample V | toEv c ∈ E ω → c ∈ l} = Set.univ := by
        ext ω; simp [hcl]
      rw [this]; exact MeasurableSet.univ
    · have : {ω : NeuronClockSample V | toEv c ∈ E ω → c ∈ l} =
          {ω : NeuronClockSample V | toEv c ∈ E ω}ᶜ := by
        ext ω; simp [hcl]
      rw [this]; exact (hmem_meas c).compl
  have hbox_eq : {ω : NeuronClockSample V | clampedBoxProcess G w γ W M η ω t = ξ} =
      ⋃ l : {l : List C // (l.map toEv).foldl (applyClampedBoxEvent G w W M) η = ξ},
        SortMatch l.1 := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    constructor
    · intro hξ
      let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
      have hin_range : ∀ p ∈ (E ω).sort (· ≤ ·), ∃ c : C, toEv c = p := by
        intro p hp
        rcases Finset.mem_union.mp ((Finset.mem_sort _).mp hp) with hpS | hpL
        · obtain ⟨i, hi, n, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hpS
          exact ⟨.inl (⟨i, hi⟩, n), rfl⟩
        · obtain ⟨i, hi, k, _, n, _, rfl, _⟩ := mem_clampedBoxLeakEvents_iff.mp hpL
          exact ⟨.inr (⟨i, hi⟩, k, n), rfl⟩
      obtain ⟨l, hl⟩ := exists_list_map_eq' toEv ((E ω).sort (· ≤ ·)) hin_range
      refine ⟨l, ?_, ?_⟩
      · rw [clampedBoxProcess] at hξ
        rwa [hl]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · exact ((hl ▸ (E ω).sort_nodup (· ≤ ·)) : (l.map toEv).Nodup).of_map _
        · intro c hc
          rw [← Finset.mem_sort (· ≤ ·), ← hl]
          exact List.mem_map_of_mem hc
        · intro c hc
          rw [← Finset.mem_sort (· ≤ ·), ← hl, List.mem_map] at hc
          obtain ⟨c', hc', heq⟩ := hc
          rwa [htoEv_inj heq] at hc'
        · have hp := (E ω).pairwise_sort (· ≤ ·)
          rw [← hl] at hp
          exact (List.pairwise_map.mp hp).imp fun h ↦ h
    · rintro ⟨l, hfold, hnd, hin, hout, hpair⟩
      have hsort := sort_eq_map_of_list' (neuronEventLinearOrder γ ω) (E ω) toEv htoEv_inj l hnd hin
        (fun p hp ↦ by
          rcases Finset.mem_union.mp hp with hpS | hpL
          · obtain ⟨i, hi, n, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hpS
            exact ⟨.inl (⟨i, hi⟩, n), hout _ hp, rfl⟩
          · obtain ⟨i, hi, k, _, n, _, rfl, _⟩ := mem_clampedBoxLeakEvents_iff.mp hpL
            exact ⟨.inr (⟨i, hi⟩, k, n), hout _ hp, rfl⟩)
        hpair
      change (let _ := neuronEventLinearOrder γ ω; (E ω).sort (· ≤ ·)).foldl
        (applyClampedBoxEvent G w W M) η = ξ
      rwa [hsort]
  rw [hbox_eq]
  exact MeasurableSet.iUnion fun l ↦ hSortMatch_meas l.1

/-- Auxiliary clamped-box API for Lemma 2. -/
theorem measurable_comp_clampedBoxProcess {V β : Type*} [DecidableEq V] [Countable V]
    [MeasurableSpace β] (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ)
    (W : Finset V) (M : ℕ) (η : NeuronConfig V) (t : ℝ) (f : NeuronConfig V → β) :
    Measurable fun ω : NeuronClockSample V ↦ f (clampedBoxProcess G w γ W M η ω t) := by
  intro s _
  have heq : (fun ω ↦ f (clampedBoxProcess G w γ W M η ω t)) ⁻¹' s =
      ⋃ ξ : {ξ : NeuronConfig V // f ξ ∈ s},
        {ω : NeuronClockSample V | clampedBoxProcess G w γ W M η ω t = ξ.1} := by
    ext ω; simp
  rw [heq]
  exact MeasurableSet.iUnion fun ξ ↦ measurableSet_eq_clampedBoxProcess G w γ W M η t ξ.1

/-- Auxiliary clamped-box API for Lemma 2. -/
theorem integrable_weightFun_clampedBoxProcess {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) {α : V → ℝ}
    (hα : ∀ i, 0 ≤ α i) {W : Finset V} {M : ℕ} {η : NeuronConfig V} (hη : IsBoxBounded W M η)
    (t : ℝ) :
    Integrable (fun ω ↦ weightFun α (clampedBoxProcess G w γ W M η ω t))
      (neuronGraphicalMeasure V) := by
  refine Integrable.of_bound
    (measurable_comp_clampedBoxProcess G w γ W M η t (weightFun α)).aestronglyMeasurable
    ((M : ℝ) * ∑ i ∈ W, α i) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (weightFun_nonneg hα _)]
  exact weightFun_clampedBoxProcess_le G w γ hα hη ω t

/-- Auxiliary clamped-box API for Lemma 2. -/
theorem clampedGenerator_weightFun_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) {c : ℝ}
    (hc : ∀ i, ∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j ≤ c * α i)
    {W : Finset V} {M : ℕ} {ξ : NeuronConfig V} (hξ : IsBoxBounded W M ξ) :
    (∑ i ∈ W, (weightFun α (spikeJumpClamp G w W M i ξ) - weightFun α ξ)) +
      γ * ∑ i ∈ W, ∑ k ∈ Finset.range M, (weightFun α (leakJump i k ξ) - weightFun α ξ) ≤
        (c - 1 - γ) * weightFun α ξ := by
  have hsp_term : ∀ i ∈ W,
      weightFun α (spikeJumpClamp G w W M i ξ) - weightFun α ξ ≤
        (c - 1) * ((ξ i : ℝ) * α i) := by
    intro i hiW
    by_cases h1 : 1 ≤ ξ i
    · have hbox := isBoxBounded_spikeJumpClamp G w i hξ
      rw [weightFun_eq_sum_of_support_subset α hbox.1,
        weightFun_eq_sum_of_support_subset α hξ.1, ← Finset.sum_sub_distrib]
      have hid : ∑ j ∈ W, ((spikeJumpClamp G w W M i ξ j : ℝ) * α j - (ξ j : ℝ) * α j) =
          -(ξ i : ℝ) * α i + ∑ j ∈ W.erase i,
            ((spikeJumpClamp G w W M i ξ j : ℝ) - (ξ j : ℝ)) * α j := by
        rw [← Finset.add_sum_erase W _ hiW]
        simp only [spikeJumpClamp_apply, hiW, h1, and_self, ↓reduceIte, Nat.cast_zero, zero_mul,
          zero_sub]
        rw [← neg_mul]
        refine congrArg (-(ξ i : ℝ) * α i + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        ring
      rw [hid]
      have hnb : ∑ j ∈ W.erase i,
          ((spikeJumpClamp G w W M i ξ j : ℝ) - (ξ j : ℝ)) * α j ≤
            ∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j := by
        have hsub : ∀ j ∈ W.erase i,
            ((spikeJumpClamp G w W M i ξ j : ℝ) - (ξ j : ℝ)) * α j ≤
              if j ∈ W ∩ G.neighborFinset i then (w i j : ℝ) * α j else 0 := by
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp only [spikeJumpClamp_apply, hiW, h1, hji, and_self, ↓reduceIte]
          split_ifs with hmem
          · have hmin : ((min M (ξ j + w i j) : ℕ) : ℝ) - (ξ j : ℝ) ≤ (w i j : ℝ) := by
              have : ((min M (ξ j + w i j) : ℕ) : ℝ) ≤ (ξ j : ℝ) + (w i j : ℝ) := by
                exact_mod_cast min_le_right M (ξ j + w i j)
              linarith
            exact mul_le_mul_of_nonneg_right hmin (hα j)
          · simp
        calc ∑ j ∈ W.erase i, ((spikeJumpClamp G w W M i ξ j : ℝ) - (ξ j : ℝ)) * α j
            ≤ ∑ j ∈ W.erase i,
                if j ∈ W ∩ G.neighborFinset i then (w i j : ℝ) * α j else 0 :=
              Finset.sum_le_sum hsub
          _ = ∑ j ∈ W.erase i ∩ (W ∩ G.neighborFinset i), (w i j : ℝ) * α j := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr (by
                ext x
                simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_erase]) fun _ _ ↦ rfl
          _ ≤ ∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.inter_subset_right.trans Finset.inter_subset_right)
                fun j _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hα j)
      have hsum_nn : 0 ≤ ∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hα j)
      have h1r : (1 : ℝ) ≤ (ξ i : ℝ) := by exact_mod_cast h1
      have hmul : ∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j ≤ (ξ i : ℝ) * (c * α i) :=
        calc ∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j
            ≤ (ξ i : ℝ) * ∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j :=
              le_mul_of_one_le_left hsum_nn h1r
          _ ≤ (ξ i : ℝ) * (c * α i) := mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _)
      linarith
    · have h0 : ξ i = 0 := by omega
      simp [spikeJumpClamp, h0]
  have hsp : ∑ i ∈ W, (weightFun α (spikeJumpClamp G w W M i ξ) - weightFun α ξ) ≤
      (c - 1) * weightFun α ξ := by
    calc ∑ i ∈ W, (weightFun α (spikeJumpClamp G w W M i ξ) - weightFun α ξ)
        ≤ ∑ i ∈ W, (c - 1) * ((ξ i : ℝ) * α i) := Finset.sum_le_sum hsp_term
      _ = (c - 1) * ∑ i ∈ W, (ξ i : ℝ) * α i := (Finset.mul_sum _ _ _).symm
      _ = (c - 1) * weightFun α ξ := by rw [weightFun_eq_sum_of_support_subset α hξ.1]
  have hlk_term : ∀ i ∈ W,
      ∑ k ∈ Finset.range M, (weightFun α (leakJump i k ξ) - weightFun α ξ) =
        -((ξ i : ℝ) * α i) := by
    intro i _
    have hsplit : ∀ k ∈ Finset.range M,
        weightFun α (leakJump i k ξ) - weightFun α ξ =
          if k < ξ i then -α i else 0 := fun k _ ↦ by
      split_ifs with hk
      · exact weightFun_leakJump_sub α i hk
      · rw [leakJump_of_le i (not_lt.mp hk), sub_self]
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter]
    have hflt : (Finset.range M).filter (fun k ↦ k < ξ i) = Finset.range (ξ i) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.2, fun hk ↦ ⟨hk.trans_le (hξ.2 i), hk⟩⟩
    rw [hflt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hlk : ∑ i ∈ W, ∑ k ∈ Finset.range M, (weightFun α (leakJump i k ξ) - weightFun α ξ) =
      -weightFun α ξ := by
    rw [Finset.sum_congr rfl hlk_term, Finset.sum_neg_distrib,
      ← weightFun_eq_sum_of_support_subset α hξ.1]
  rw [hlk]
  linarith


end ClampedBoxAndLemma2

end Papers.arxiv_2102_03416

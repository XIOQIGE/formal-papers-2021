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

public import Papers.arxiv_2102_03416.AppendixLemmas
public import Papers.arxiv_2102_03416.WeightingBounds

import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.Basic
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Upper Bounds on Critical Values (Remark 1, Propositions 1 and 2)

This module formalizes Remark 1 (`\label{Rmk1}`), Proposition 2 (`\label{Prop2}`, `\eqref{IThm}`),
its general bounded-degree graph remark, and Proposition 1 (`\label{Prop1}`, `\eqref{eq1}`).

## Main declarations

* `Papers.«arxiv-2102.03416».exists_counterexample_remark1`: counterexample showing that the
  piecewise function `phiGamma` in Remark 1 (`\label{Rmk1}`) does not always attain its global
  minimum at `rhoStar`.
* `Papers.«arxiv-2102.03416».isStrictMinOn_phiGammaSmooth_rhoStar`,
  `Papers.«arxiv-2102.03416».isStrictMinOn_phiGamma_rhoStar_of_lt`,
  `Papers.«arxiv-2102.03416».phiGamma_rhoStar_le`: sharp repair of Remark 1 and unconditional
  upper bound `phiGamma hd w γ (rhoStar hd w) ≤ exp(2√(w₁ w₂ (d-1)) - 1 - γ)`.
* `Papers.«arxiv-2102.03416».proposition2_expectation_le`,
  `Papers.«arxiv-2102.03416».probGlobalSurvival_eq_zero_of_ge_lambdaSup_sub_one`,
  `Papers.«arxiv-2102.03416».gammaGlobal_le_lambdaSup_sub_one`,
  `Papers.«arxiv-2102.03416».proposition2_regularTree`: Proposition 2 (`\label{Prop2}`) and the
  general connected bounded-degree graph remark.
* `Papers.«arxiv-2102.03416».setIntegral_nuRho_neuronProcess_add_le`,
  `Papers.«arxiv-2102.03416».supermartingale_nuRho_div_pow`,
  `Papers.«arxiv-2102.03416».probLocalSurvival_eq_zero_of_gt`,
  `Papers.«arxiv-2102.03416».proposition1_gammaLocal_le`: supermartingale inequality
  `\eqref{eq1}` and Proposition 1 (`\label{Prop1}`).

## Source correspondence

* `main.tex`: Section `\label{SEC3}` (`\label{Rmk1}`,
  `\label{Prop2}`, general-graph Remark at lines 342--344, `\label{Prop1}`, `\eqref{eq1}`).

## Formalization notes

Remark 1 (`\label{Rmk1}`, `main.tex:288-290`, `arXiv:2102.03416v2`) states that the piecewise
function `phiGamma` attains its unique global minimum at `rhoStar = √(w₁ / (w₂ (d - 1)))`. This
holds for the smooth branch `phiGammaSmooth`, and for piecewise `phiGamma` when `rhoStar = 1` or
`2√(w₁ w₂ (d - 1)) < λ`, but fails in general at `ρ = 1` because `λ` can be strictly smaller than
`2√(w₁ w₂ (d - 1))`. See `Papers/arxiv-2102.03416/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_03416

/-! ### Remark 1: Counterexample and Sharp Repair -/

section Remark1

/-- Algebraic identity for the smooth branch `w₁ ρ⁻¹ + w₂ (d - 1) ρ` at `rhoStar`. -/
theorem smoothBranch_rhoStar {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] :
    (w1 hd w : ℝ) * (rhoStar hd w)⁻¹ + (w2 hd w : ℝ) * ((d : ℝ) - 1) * rhoStar hd w =
      2 * Real.sqrt ((w1 hd w : ℝ) * (w2 hd w : ℝ) * ((d : ℝ) - 1)) := by
  have hw1 : (0 : ℝ) < (w1 hd w : ℝ) := by exact_mod_cast one_le_w1 hd w
  have hw2 : (0 : ℝ) < (w2 hd w : ℝ) := by exact_mod_cast one_le_w2 hd w
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hprod : 0 < (w2 hd w : ℝ) * ((d : ℝ) - 1) := mul_pos hw2 hd1
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [rhoStar_def, hd_sub, Real.sqrt_div hw1.le, inv_div]
  have hsq1 : Real.sqrt (w1 hd w : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hw1).ne'
  have hsq2 : Real.sqrt ((w2 hd w : ℝ) * ((d : ℝ) - 1)) ≠ 0 := (Real.sqrt_pos.mpr hprod).ne'
  have h1 : (w1 hd w : ℝ) * (Real.sqrt ((w2 hd w : ℝ) * ((d : ℝ) - 1)) /
      Real.sqrt (w1 hd w : ℝ)) =
      Real.sqrt (w1 hd w : ℝ) * Real.sqrt ((w2 hd w : ℝ) * ((d : ℝ) - 1)) := by
    field_simp [hsq1]; rw [Real.sq_sqrt hw1.le]
  have h2 : (w2 hd w : ℝ) * ((d : ℝ) - 1) * (Real.sqrt (w1 hd w : ℝ) /
      Real.sqrt ((w2 hd w : ℝ) * ((d : ℝ) - 1))) =
      Real.sqrt (w1 hd w : ℝ) * Real.sqrt ((w2 hd w : ℝ) * ((d : ℝ) - 1)) := by
    field_simp [hsq2]; rw [Real.sq_sqrt hprod.le]
  rw [h1, h2, ← Real.sqrt_mul hw1.le, ← mul_assoc]
  ring

/-- Strict AM-GM comparison for `phiGammaSmooth` on `(0, ∞)` with unique global minimum at
`rhoStar`. -/
theorem isStrictMinOn_phiGammaSmooth_rhoStar {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] (γ : ℝ) :
    ∀ ⦃ρ : ℝ⦄, 0 < ρ → ρ ≠ rhoStar hd w →
      phiGammaSmooth hd w γ (rhoStar hd w) < phiGammaSmooth hd w γ ρ := by
  intro ρ hρ hne
  have hw1 : (0 : ℝ) < (w1 hd w : ℝ) := by exact_mod_cast one_le_w1 hd w
  have hw2 : (0 : ℝ) < (w2 hd w : ℝ) := by exact_mod_cast one_le_w2 hd w
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hprod : 0 < (w2 hd w : ℝ) * ((d : ℝ) - 1) := mul_pos hw2 hd1
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [phiGammaSmooth_def, phiGammaSmooth_def, hd_sub, Real.exp_lt_exp]
  rw [smoothBranch_rhoStar hd w]
  have hdiff :
      (w1 hd w : ℝ) * ρ⁻¹ + (w2 hd w : ℝ) * ((d : ℝ) - 1) * ρ -
        2 * Real.sqrt ((w1 hd w : ℝ) * (w2 hd w : ℝ) * ((d : ℝ) - 1)) =
      (Real.sqrt ((w1 hd w : ℝ) * ρ⁻¹) -
        Real.sqrt ((w2 hd w : ℝ) * ((d : ℝ) - 1) * ρ)) ^ 2 := by
    rw [sub_sq, Real.sq_sqrt (mul_nonneg hw1.le (inv_nonneg.mpr hρ.le)),
      Real.sq_sqrt (mul_nonneg hprod.le hρ.le), mul_assoc 2,
      ← Real.sqrt_mul (mul_nonneg hw1.le (inv_nonneg.mpr hρ.le))]
    have hmul : (w1 hd w : ℝ) * ρ⁻¹ * ((w2 hd w : ℝ) * ((d : ℝ) - 1) * ρ) =
        (w1 hd w : ℝ) * (w2 hd w : ℝ) * ((d : ℝ) - 1) := by
      field_simp [hρ.ne']
    rw [hmul]; ring
  have hne_sq : Real.sqrt ((w1 hd w : ℝ) * ρ⁻¹) ≠
      Real.sqrt ((w2 hd w : ℝ) * ((d : ℝ) - 1) * ρ) := by
    intro heq
    have hsq := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (mul_nonneg hw1.le (inv_nonneg.mpr hρ.le)),
      Real.sq_sqrt (mul_nonneg hprod.le hρ.le)] at hsq
    have hρ2 : ρ ^ 2 = (w1 hd w : ℝ) / ((w2 hd w : ℝ) * ((d : ℝ) - 1)) := by
      field_simp [hρ.ne', hprod.ne'] at hsq ⊢
      linarith
    have hρeq : ρ = rhoStar hd w := by
      rw [rhoStar_def, hd_sub, ← hρ2, Real.sqrt_sq hρ.le]
    exact hne hρeq
  have hpos_sq : 0 < (Real.sqrt ((w1 hd w : ℝ) * ρ⁻¹) -
      Real.sqrt ((w2 hd w : ℝ) * ((d : ℝ) - 1) * ρ)) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hne_sq)
  linarith

/-- On `regularTreeGraph d`, `lambdaSup` is bounded above by `w₁ + w₂ (d - 1)`. -/
theorem lambdaSup_le_w1_add_w2_mul {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] :
    lambdaSup (regularTreeGraph d) w ≤ w1 hd w + w2 hd w * (d - 1) := by
  rw [lambdaSup_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨i, rfl⟩
  dsimp only
  rw [neighborFinset_regularTreeGraph_eq hd i,
    Finset.sum_insert (treeParent_notMem_childrenFinset hd i)]
  have hpar : w i (treeParent hd i) ≤ w1 hd w := le_w1 hd (treeLevel_treeParent hd i)
  have hch : ∑ j ∈ childrenFinset_treeLevel hd i, w i j ≤ w2 hd w * (d - 1) := by
    calc ∑ j ∈ childrenFinset_treeLevel hd i, w i j
        ≤ ∑ _j ∈ childrenFinset_treeLevel hd i, w2 hd w :=
          Finset.sum_le_sum fun j hj ↦ le_w2 hd ((mem_childrenFinset_treeLevel hd).mp hj).2
      _ = (childrenFinset_treeLevel hd i).card * w2 hd w := by simp
      _ = w2 hd w * (d - 1) := by rw [card_childrenFinset_treeLevel hd i, mul_comm]
  exact Nat.add_le_add hpar hch

/-- Unconditional upper bound on `phiGamma hd w γ (rhoStar hd w)`: whether or not `rhoStar = 1`,
`phiGamma hd w γ (rhoStar hd w) ≤ exp(2√(w₁ w₂ (d - 1)) - 1 - γ)`. -/
theorem phiGamma_rhoStar_le {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] (γ : ℝ) :
    phiGamma hd w γ (rhoStar hd w) ≤
      Real.exp (2 * Real.sqrt ((w1 hd w : ℝ) * (w2 hd w : ℝ) * ((d : ℝ) - 1)) - 1 - γ) := by
  rw [phiGamma_def]
  apply Real.exp_le_exp.mpr
  by_cases h1 : rhoStar hd w = 1
  · rw [h1, cRho_one]
    have hlam : (lambdaSup (regularTreeGraph d) w : ℝ) ≤
        (w1 hd w : ℝ) + (w2 hd w : ℝ) * ((d : ℝ) - 1) := by
      have h := lambdaSup_le_w1_add_w2_mul hd w
      have hcast : ((w1 hd w + w2 hd w * (d - 1) : ℕ) : ℝ) =
          (w1 hd w : ℝ) + (w2 hd w : ℝ) * ((d : ℝ) - 1) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast h
    have hsm := smoothBranch_rhoStar hd w
    rw [h1, inv_one, mul_one, mul_one] at hsm
    linarith
  · have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [cRho_of_ne_one hd w h1, hd_sub, smoothBranch_rhoStar hd w]

/-- Whenever `γ > 2√(w₁ w₂ (d - 1)) - 1`, we have `phiGamma hd w γ (rhoStar hd w) < 1`. -/
theorem phiGamma_rhoStar_lt_one {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] {γ : ℝ}
    (hγ : 2 * Real.sqrt ((w1 hd w : ℝ) * (w2 hd w : ℝ) * ((d : ℝ) - 1)) - 1 < γ) :
    phiGamma hd w γ (rhoStar hd w) < 1 := by
  refine (phiGamma_rhoStar_le hd w γ).trans_lt ?_
  rw [Real.exp_lt_one_iff]
  linarith

/-- Sharp repair of Remark 1 (`\label{Rmk1}`): the piecewise function `phiGamma` attains its unique
global minimum on `(0, ∞)` at `rhoStar` whenever `2√(w₁ w₂ (d - 1)) < λ` or `rhoStar = 1`. -/
theorem isStrictMinOn_phiGamma_rhoStar_of_lt {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] (γ : ℝ)
    (hcond : 2 * Real.sqrt ((w1 hd w : ℝ) * (w2 hd w : ℝ) * ((d : ℝ) - 1)) <
        (lambdaSup (regularTreeGraph d) w : ℝ) ∨ rhoStar hd w = 1) :
    ∀ ⦃ρ : ℝ⦄, 0 < ρ → ρ ≠ rhoStar hd w →
      phiGamma hd w γ (rhoStar hd w) < phiGamma hd w γ ρ := by
  intro ρ hρ hne
  by_cases hρ1 : ρ = 1
  · subst hρ1
    rcases hcond with hlt | h1
    · have hstar_ne : rhoStar hd w ≠ 1 := fun h ↦ hne h.symm
      have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [phiGamma_def, phiGamma_def, cRho_of_ne_one hd w hstar_ne, cRho_one, hd_sub,
        smoothBranch_rhoStar hd w, Real.exp_lt_exp]
      linarith
    · exact absurd h1.symm hne
  · have hsm := isStrictMinOn_phiGammaSmooth_rhoStar hd w γ hρ hne
    have hle := phiGamma_rhoStar_le hd w γ
    have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hsm_star : phiGammaSmooth hd w γ (rhoStar hd w) =
        Real.exp (2 * Real.sqrt ((w1 hd w : ℝ) * (w2 hd w : ℝ) * ((d : ℝ) - 1)) - 1 - γ) := by
      rw [phiGammaSmooth_def, hd_sub, smoothBranch_rhoStar hd w]
    have hphi_eq : phiGamma hd w γ ρ = phiGammaSmooth hd w γ ρ := by
      rw [phiGamma_def, cRho_of_ne_one hd w hρ1, phiGammaSmooth_def]
    rw [hphi_eq]
    exact lt_of_le_of_lt (hsm_star ▸ hle) hsm

/-- **Counterexample to Remark 1 (`\label{Rmk1}`, `main.tex:288-290`):** On the 3-regular tree
`regularTreeGraph 3`, assigning weight `2` to the single edge `{o, parent(o)}` and weight `1` to
all other edges defines a symmetric `IsValidWeightMatrix` with `w₁ = 2`, `w₂ = 2`, `λ = 4`, and
`ρ_* = 1 / √2 ≠ 1`, for which `φ_γ(1) = exp(3 - γ) < exp(4√2 - 1 - γ) = φ_γ(ρ_*)` for every
`γ : ℝ`. -/
theorem exists_counterexample_remark1 :
    ∃ (w : RegularTreeVertex 3 → RegularTreeVertex 3 → ℕ),
      IsValidWeightMatrix (regularTreeGraph 3) w ∧
      (∀ i j, w i j = w j i) ∧
      ∀ γ : ℝ, phiGamma (by omega : 2 ≤ 3) w γ 1 <
        phiGamma (by omega : 2 ≤ 3) w γ (rhoStar (by omega : 2 ≤ 3) w) := by
  classical
  have hd : 2 ≤ 3 := by omega
  let G := regularTreeGraph 3
  let o := regularTreeRoot 3
  let p := treeParent hd o
  have hadj_op : G.Adj o p := adj_treeParent hd o
  have hne_op : o ≠ p := G.ne_of_adj hadj_op
  let w : RegularTreeVertex 3 → RegularTreeVertex 3 → ℕ := fun i j ↦
    if (i = o ∧ j = p) ∨ (i = p ∧ j = o) then 2 else if G.Adj i j then 1 else 0
  have hsymm : ∀ i j, w i j = w j i := fun i j ↦ by
    dsimp only [w]
    by_cases h1 : (i = o ∧ j = p) ∨ (i = p ∧ j = o)
    · have h2 : (j = o ∧ i = p) ∨ (j = p ∧ i = o) := by tauto
      simp [h1, h2]
    · have h2 : ¬ ((j = o ∧ i = p) ∨ (j = p ∧ i = o)) := by tauto
      simp only [h1, h2, ↓reduceIte]
      by_cases hadj : G.Adj i j
      · simp [hadj, hadj.symm]
      · simp [hadj, show ¬ G.Adj j i from fun h ↦ hadj h.symm]
  have hvalid : IsValidWeightMatrix G w :=
    { off_adj := fun i j hna ↦ by
        dsimp only [w]
        have h1 : ¬ ((i = o ∧ j = p) ∨ (i = p ∧ j = o)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hna hadj_op
          · exact hna hadj_op.symm
        simp [h1, hna]
      pos_on_adj := fun i j ha ↦ by
        dsimp only [w]
        split_ifs <;> omega
      bddAbove_rowSum := ⟨6, by
        rintro _ ⟨i, rfl⟩
        calc ∑ j ∈ G.neighborFinset i, w i j
            ≤ ∑ _j ∈ G.neighborFinset i, 2 := Finset.sum_le_sum fun j _ ↦ by
              dsimp only [w]; split_ifs <;> omega
          _ = (G.neighborFinset i).card * 2 := by simp
          _ = 6 := by
              rw [show (G.neighborFinset _).card = G.degree _ from rfl,
                degree_regularTreeGraph 3 i]⟩ }
  have : IsValidWeightMatrix G w := hvalid
  have hw_le2 : ∀ i j, w i j ≤ 2 := fun i j ↦ by dsimp only [w]; split_ifs <;> omega
  have hrow_le4 : ∀ i, ∑ j ∈ G.neighborFinset i, w i j ≤ 4 := fun i ↦ by
    by_cases hi : i = o ∨ i = p
    · rcases hi with rfl | rfl
      · have hp_mem : p ∈ G.neighborFinset o := (G.mem_neighborFinset o p).mpr hadj_op
        rw [← Finset.add_sum_erase _ _ hp_mem]
        have hwop : w o p = 2 := by simp [w]
        have hrest : ∑ j ∈ (G.neighborFinset o).erase p, w o j ≤ 2 := by
          calc ∑ j ∈ (G.neighborFinset o).erase p, w o j
              ≤ ∑ _j ∈ (G.neighborFinset o).erase p, 1 := Finset.sum_le_sum fun j hj ↦ by
                have hne : j ≠ p := (Finset.mem_erase.mp hj).1
                have : ¬ ((o = o ∧ j = p) ∨ (o = p ∧ j = o)) := by
                  rintro (⟨_, rfl⟩ | ⟨h, _⟩) <;> [exact hne rfl; exact hne_op h]
                dsimp only [w]; split_ifs <;> omega
            _ = ((G.neighborFinset o).erase p).card := by simp
            _ = 2 := by
                rw [Finset.card_erase_of_mem hp_mem, SimpleGraph.card_neighborFinset_eq_degree,
                  degree_regularTreeGraph 3 o]
        omega
      · have ho_mem : o ∈ G.neighborFinset p := (G.mem_neighborFinset p o).mpr hadj_op.symm
        rw [← Finset.add_sum_erase _ _ ho_mem]
        have hwpo : w p o = 2 := by simp [w]
        have hrest : ∑ j ∈ (G.neighborFinset p).erase o, w p j ≤ 2 := by
          calc ∑ j ∈ (G.neighborFinset p).erase o, w p j
              ≤ ∑ _j ∈ (G.neighborFinset p).erase o, 1 := Finset.sum_le_sum fun j hj ↦ by
                have hne : j ≠ o := (Finset.mem_erase.mp hj).1
                have : ¬ ((p = o ∧ j = p) ∨ (p = p ∧ j = o)) := by
                  rintro (⟨h, _⟩ | ⟨_, rfl⟩) <;> [exact hne_op h.symm; exact hne rfl]
                dsimp only [w]; split_ifs <;> omega
            _ = ((G.neighborFinset p).erase o).card := by simp
            _ = 2 := by
                rw [Finset.card_erase_of_mem ho_mem, SimpleGraph.card_neighborFinset_eq_degree,
                  degree_regularTreeGraph 3 p]
        omega
    · push Not at hi
      calc ∑ j ∈ G.neighborFinset i, w i j
          ≤ ∑ _j ∈ G.neighborFinset i, 1 := Finset.sum_le_sum fun j _ ↦ by
            have : ¬ ((i = o ∧ j = p) ∨ (i = p ∧ j = o)) := by
              rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact hi.1 h; exact hi.2 h]
            dsimp only [w]; split_ifs <;> omega
        _ = (G.neighborFinset i).card := by simp
        _ = 3 := by
            rw [show (G.neighborFinset _).card = G.degree _ from rfl,
              degree_regularTreeGraph 3 i]
        _ ≤ 4 := by omega
  have hlam : lambdaSup G w ≤ 4 := by
    rw [lambdaSup_def]
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact hrow_le4 i)
  have hlev_p : treeLevel hd p = treeLevel hd o - 1 := treeLevel_treeParent hd o
  have hlev_o : treeLevel hd o = treeLevel hd p + 1 := by omega
  have hw1_eq : w1 hd w = 2 := by
    refine le_antisymm ?_ ?_
    · exact csSup_le ⟨w o p, o, p, hadj_op, hlev_p, rfl⟩
        (by rintro _ ⟨i, j, _, _, rfl⟩; exact hw_le2 i j)
    · have := le_w1 hd (w := w) hlev_p
      have hwop : w o p = 2 := by simp [w]
      rwa [hwop] at this
  have hw2_eq : w2 hd w = 2 := by
    refine le_antisymm ?_ ?_
    · exact csSup_le ⟨w p o, p, o, hadj_op.symm, hlev_o, rfl⟩
        (by rintro _ ⟨i, j, _, _, rfl⟩; exact hw_le2 i j)
    · have := le_w2 hd (w := w) hlev_o
      have hwpo : w p o = 2 := by simp [w]
      rwa [hwpo] at this
  have hstar_ne : rhoStar hd w ≠ 1 := by
    rw [rhoStar_def, hw1_eq, hw2_eq]
    intro h
    have hsq := congrArg (· ^ 2) h
    norm_num at hsq
  refine ⟨w, hvalid, hsymm, fun γ ↦ ?_⟩
  have hsm3 := smoothBranch_rhoStar hd w
  have hcast3 : ((3 - 1 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) - 1 := by norm_num
  rw [phiGamma_def, phiGamma_def, cRho_one, cRho_of_ne_one hd w hstar_ne, hcast3, hsm3,
    hw1_eq, hw2_eq, Real.exp_lt_exp]
  have hlam_r : (lambdaSup G w : ℝ) ≤ 4 := by exact_mod_cast hlam
  have hlt : (4 : ℝ) < 2 * Real.sqrt ((2 : ℝ) * 2 * ((3 : ℝ) - 1)) := by
    have h8 : (2 : ℝ) < Real.sqrt 8 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have heq : (2 : ℝ) * 2 * ((3 : ℝ) - 1) = 8 := by norm_num
    rw [heq]; linarith
  push_cast; linarith

end Remark1

/-! ### Proposition 2 and the General Connected Bounded-Degree Graph Remark -/

section Proposition2

/-- **Proposition 2 (`\label{Prop2}`, `\eqref{IThm}`)** expectation bound on any bounded-degree
graph: `𝔼_w(|ξ_t^{e_o}|) ≤ exp((λ - 1 - γ) t)`. -/
theorem proposition2_expectation_le {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {γ : ℝ} (hγ : 0 ≤ γ) (o : V)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (totalPotential (neuronProcess G w γ (unitConfig o) ω t) : ℝ)
        ∂(neuronGraphicalMeasure V) ≤
      Real.exp (((lambdaSup G w : ℝ) - 1 - γ) * t) := by
  simpa [totalPotential_unitConfig] using
    integral_totalPotential_neuronProcess_le G w hdeg hγ (unitConfig o) ht

/-- Strict-supercritical global extinction (`γ > λ - 1`) on any bounded-degree graph. -/
theorem probGlobalSurvival_eq_zero_of_gt_lambdaSup_sub_one {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hgt : (lambdaSup G w : ℝ) - 1 < γ) (o : V) :
    probGlobalSurvival G w γ o = 0 := by
  let P := neuronGraphicalMeasure V
  have hlim := tendsto_prob_totalPotential_ge_one_atTop G w hdeg γ (unitConfig o)
  rw [← probGlobalSurvival_def] at hlim
  have hle (t : ℝ) (ht : 0 ≤ t) :
      P.real {ω | 1 ≤ totalPotential (neuronProcess G w γ (unitConfig o) ω t)} ≤
        Real.exp (((lambdaSup G w : ℝ) - 1 - γ) * t) := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (f := fun ω ↦ (totalPotential (neuronProcess G w γ (unitConfig o) ω t) : ℝ))
      (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
      (integrable_totalPotential_neuronProcess G w hdeg hγ (unitConfig o) ht) 1
    have hset : {ω | (1 : ℝ) ≤ (totalPotential (neuronProcess G w γ (unitConfig o) ω t) : ℝ)} =
        {ω | 1 ≤ totalPotential (neuronProcess G w γ (unitConfig o) ω t)} := by
      ext ω; exact_mod_cast Iff.rfl
    rw [one_mul, hset] at hmarkov
    exact hmarkov.trans (proposition2_expectation_le G w hdeg hγ o ht)
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (((lambdaSup G w : ℝ) - 1 - γ) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
  have hle0 : probGlobalSurvival G w γ o ≤ 0 :=
    le_of_tendsto_of_tendsto hlim hexp_lim (Filter.eventually_atTop.mpr ⟨0, hle⟩)
  exact le_antisymm hle0 (by rw [probGlobalSurvival_def]; exact measureReal_nonneg)

/-- **Proposition 2 (`\label{Prop2}`)** critical-point and supercritical global extinction
(`γ ≥ λ - 1`) on any bounded-degree graph with `2 ≤ λ`. -/
theorem probGlobalSurvival_eq_zero_of_ge_lambdaSup_sub_one {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (hlam : 2 ≤ lambdaSup G w)
    {γ : ℝ} (hge : (lambdaSup G w : ℝ) - 1 ≤ γ) (o : V) :
    probGlobalSurvival G w γ o = 0 := by
  have hlam_r : (2 : ℝ) ≤ (lambdaSup G w : ℝ) := by exact_mod_cast hlam
  have hγ_pos : 0 < γ := by linarith
  rcases hge.lt_or_eq with hgt | hEq
  · exact probGlobalSurvival_eq_zero_of_gt_lambdaSup_sub_one G w hdeg hγ_pos.le hgt o
  · subst hEq
    let P := neuronGraphicalMeasure V
    let Ω := neuronGlobalSurvivalEvent G w ((lambdaSup G w : ℝ) - 1) (unitConfig o)
    by_contra hne
    have hpos : 0 < P.real Ω :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm (by simpa [probGlobalSurvival_def, Ω] using hne))
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / P.real Ω)
    have hK_pos : 0 < (K : ℝ) := lt_trans (div_pos one_pos hpos) hK
    have hKP : 1 < (K : ℝ) * P.real Ω := (div_lt_iff₀ hpos).mp hK
    let A (N : ℕ) : Set (NeuronClockSample V) :=
      {ω | ∀ n : ℕ, N ≤ n → K ≤ totalPotential (neuronProcess G w
        ((lambdaSup G w : ℝ) - 1) (unitConfig o) ω (n : ℝ))}
    have hA_meas (N : ℕ) : MeasurableSet (A N) := by
      have hEqA : A N = ⋂ n ∈ {n : ℕ | N ≤ n},
          (fun ω ↦ totalPotential (neuronProcess G w
            ((lambdaSup G w : ℝ) - 1) (unitConfig o) ω (n : ℝ))) ⁻¹' Set.Ici K := by
        ext ω; simp [A]
      rw [hEqA]
      exact MeasurableSet.biInter (Set.to_countable _) fun n _ ↦
        (measurable_comp_neuronProcess G w ((lambdaSup G w : ℝ) - 1) (unitConfig o) (n : ℝ)
          totalPotential) measurableSet_Ici
    have hA_mono : Monotone A := fun N₁ N₂ hN ω hω n hn ↦ hω n (hN.trans hn)
    have hlim_A : Tendsto (fun N ↦ P.real (A N)) atTop (𝓝 (P.real (⋃ N, A N))) := by
      simp only [Measure.real_def]
      exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
        (tendsto_measure_iUnion_atTop hA_mono)
    have hae_sub : ∀ᵐ ω ∂P, ω ∈ Ω → ω ∈ ⋃ N, A N := by
      filter_upwards [lemma1_ae_tendsto_totalPotential_atTop G w hdeg hγ_pos o] with ω hdiv hω
      obtain ⟨T, hT⟩ := Filter.tendsto_atTop_atTop.mp (hdiv hω) K
      obtain ⟨N, hN⟩ := exists_nat_ge T
      exact Set.mem_iUnion.mpr ⟨N, fun n hn ↦ hT (n : ℝ) (hN.trans (by exact_mod_cast hn))⟩
    have hΩ_le : P.real Ω ≤ P.real (⋃ N, A N) := by
      have hdiff : P (Ω \ ⋃ N, A N) = 0 := by
        have hcomp : ∀ᵐ ω ∂P, ω ∉ Ω \ ⋃ N, A N := by
          filter_upwards [hae_sub] with ω hω hmem
          exact hmem.2 (hω hmem.1)
        rw [ae_iff] at hcomp; convert hcomp using 2; ext ω; simp only [Set.mem_ofPred_eq, not_not]
      have hsub : Ω ⊆ (⋃ N, A N) ∪ (Ω \ ⋃ N, A N) := fun ω hω ↦ by
        by_cases h : ω ∈ ⋃ N, A N
        · exact Or.inl h
        · exact Or.inr ⟨hω, h⟩
      have hle_m : P Ω ≤ P (⋃ N, A N) := by
        calc P Ω ≤ P ((⋃ N, A N) ∪ (Ω \ ⋃ N, A N)) := measure_mono hsub
          _ ≤ P (⋃ N, A N) + P (Ω \ ⋃ N, A N) := measure_union_le _ _
          _ = P (⋃ N, A N) := by rw [hdiff, add_zero]
      exact ENNReal.toReal_mono (measure_ne_top P _) hle_m
    have hlim_mul : Tendsto (fun N ↦ (K : ℝ) * P.real (A N)) atTop
        (𝓝 ((K : ℝ) * P.real (⋃ N, A N))) := hlim_A.const_mul (K : ℝ)
    have hgt1 : 1 < (K : ℝ) * P.real (⋃ N, A N) :=
      lt_of_lt_of_le hKP (mul_le_mul_of_nonneg_left hΩ_le hK_pos.le)
    obtain ⟨N, hN⟩ := (Filter.eventually_atTop.mp (hlim_mul.eventually (Ioi_mem_nhds hgt1)))
    have hN1 : 1 < (K : ℝ) * P.real (A N) := hN N le_rfl
    have hsubK : A N ⊆ {ω | (K : ℝ) ≤ (totalPotential (neuronProcess G w
        ((lambdaSup G w : ℝ) - 1) (unitConfig o) ω (N : ℝ)) : ℝ)} := fun ω hω ↦ by
      exact_mod_cast hω N le_rfl
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (f := fun ω ↦ (totalPotential (neuronProcess G w
        ((lambdaSup G w : ℝ) - 1) (unitConfig o) ω (N : ℝ)) : ℝ))
      (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
      (integrable_totalPotential_neuronProcess G w hdeg hγ_pos.le (unitConfig o)
        (Nat.cast_nonneg N)) (K : ℝ)
    have hexp := proposition2_expectation_le G w hdeg hγ_pos.le o (Nat.cast_nonneg N)
    simp only [sub_self, zero_mul, Real.exp_zero] at hexp
    have hle1 : (K : ℝ) * P.real (A N) ≤ 1 := by
      calc (K : ℝ) * P.real (A N)
          ≤ (K : ℝ) * P.real {ω | (K : ℝ) ≤ (totalPotential (neuronProcess G w
              ((lambdaSup G w : ℝ) - 1) (unitConfig o) ω (N : ℝ)) : ℝ)} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsubK) hK_pos.le
        _ ≤ ∫ ω, (totalPotential (neuronProcess G w
              ((lambdaSup G w : ℝ) - 1) (unitConfig o) ω (N : ℝ)) : ℝ) ∂P := hmarkov
        _ ≤ 1 := hexp
    linarith

/-- Every connected locally finite graph on an infinite vertex set has a vertex of degree at least
`2`, hence `2 ≤ lambdaSup G w` for every valid weight matrix `w`. -/
theorem two_le_lambdaSup_of_connected_infinite {V : Type*} [Infinite V] (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) (w : V → V → ℕ) [IsValidWeightMatrix G w] :
    2 ≤ lambdaSup G w := by
  classical
  by_contra hlt
  have hdeg_le : ∀ v : V, G.degree v ≤ 1 := fun v ↦
    (degree_le_lambdaSup (G := G) (w := w) v).trans (by omega)
  obtain ⟨v₀⟩ := hconn.nonempty
  have hwalk : ∀ {a b : V} (_q : G.Walk a b),
      (a = v₀ ∨ G.Adj v₀ a) → (b = v₀ ∨ G.Adj v₀ b) := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha
      refine ih ?_
      rcases ha with rfl | hv₀a
      · exact Or.inr hab
      · have hcard : (G.neighborFinset a).card ≤ 1 := by
          exact hdeg_le a
        have hv₀_mem : v₀ ∈ G.neighborFinset a := (G.mem_neighborFinset a v₀).mpr hv₀a.symm
        have hb_mem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
        exact Or.inl (Finset.card_le_one.mp hcard _ hb_mem _ hv₀_mem)
  have hsub : (Set.univ : Set V) ⊆ ↑(insert v₀ (G.neighborFinset v₀)) := by
    intro v _
    obtain ⟨q⟩ := hconn v₀ v
    rcases hwalk q (Or.inl rfl) with rfl | hadj
    · simp
    · simp [hadj]
  exact Set.infinite_univ ((Finset.finite_toSet _).subset hsub)

/-- **General-graph upper bound on `gammaGlobal`:** On any bounded-degree graph `G` with
`1 ≤ lambdaSup G w`, `gammaGlobal G w o ≤ λ - 1`. -/
theorem gammaGlobal_le_lambdaSup_sub_one {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (hlam : 1 ≤ lambdaSup G w) (o : V) :
    gammaGlobal G w o ≤ (lambdaSup G w : ℝ) - 1 := by
  rw [gammaGlobal_def]
  have hnonneg : 0 ≤ (lambdaSup G w : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (lambdaSup G w : ℝ) := by exact_mod_cast hlam
    linarith
  refine Real.sSup_le ?_ hnonneg
  rintro γ ⟨hγ, hpos⟩
  by_contra hgt
  have hzero := probGlobalSurvival_eq_zero_of_gt_lambdaSup_sub_one G w hdeg hγ (not_le.mp hgt) o
  linarith

/-- **Proposition 2 (`\label{Prop2}`, `\eqref{IThm}`)** on homogeneous trees `regularTreeGraph d`
(`d ≥ 2`): exponential upper bound on `𝔼_w(|ξ_t^{e_o}|)`, global extinction for all `γ ≥ λ - 1`,
and `γ_g ≤ λ - 1`. -/
theorem proposition2_regularTree {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] :
    (∀ {γ t : ℝ}, 0 ≤ γ → 0 ≤ t →
      ∫ ω, (totalPotential (neuronProcess (regularTreeGraph d) w γ
        (unitConfig (regularTreeRoot d)) ω t) : ℝ) ∂(neuronGraphicalMeasure (RegularTreeVertex d)) ≤
        Real.exp (((lambdaSup (regularTreeGraph d) w : ℝ) - 1 - γ) * t)) ∧
    (∀ {γ : ℝ}, (lambdaSup (regularTreeGraph d) w : ℝ) - 1 ≤ γ →
      probGlobalSurvival (regularTreeGraph d) w γ (regularTreeRoot d) = 0) ∧
    gammaGlobal (regularTreeGraph d) w (regularTreeRoot d) ≤
      (lambdaSup (regularTreeGraph d) w : ℝ) - 1 := by
  have hdeg : ∀ v : RegularTreeVertex d, (regularTreeGraph d).degree v ≤ d :=
    fun v ↦ (degree_regularTreeGraph d v).le
  have hlam : 2 ≤ lambdaSup (regularTreeGraph d) w := two_le_lambdaSup_regularTree hd w
  exact ⟨fun hγ ht ↦ proposition2_expectation_le (regularTreeGraph d) w hdeg hγ _ ht,
    fun hge ↦ probGlobalSurvival_eq_zero_of_ge_lambdaSup_sub_one (regularTreeGraph d) w hdeg
      hlam hge _,
    gammaGlobal_le_lambdaSup_sub_one (regularTreeGraph d) w hdeg (by omega) _⟩

end Proposition2

/-! ### Proposition 1: Supermartingale `\eqref{eq1}` and Local Extinction -/

section Proposition1

/-- Discrete-time natural filtration `ℱ_n = σ(neuronBefore γ n)` on `NeuronClockSample V`. -/
def neuronNatFiltration {V : Type*} {γ : ℝ} (hγ : 0 ≤ γ) :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (NeuronClockSample V)) where
  seq n := MeasurableSpace.comap (neuronBefore γ (n : ℝ)) inferInstance
  mono' m n hmn := by
    rintro s ⟨B, hB, rfl⟩
    refine ⟨(fun ω ↦ neuronBefore γ (m : ℝ) ω) ⁻¹' B,
      (measurable_neuronBefore γ (m : ℝ)) hB, ?_⟩
    ext ω
    simp only [Set.mem_preimage]
    rw [neuronBefore_neuronBefore_of_le hγ (by exact_mod_cast hmn) ω]
  le' n := (measurable_neuronBefore γ (n : ℝ)).comap_le

/-- Markov conditional-expectation inequality **`\eqref{eq1}`** in set-integral form: for any
`s, t ≥ 0`, `ρ > 0`, `γ ≥ 0`, and any `neuronBefore γ s`-measurable event `A`,
`∫ ω in A, ν_ρ(ξ_{s+t}^η) ≤ (φ_γ(ρ))^t ∫ ω in A, ν_ρ(ξ_s^η)`. -/
theorem setIntegral_nuRho_neuronProcess_add_le {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] {γ ρ s t : ℝ} (hγ : 0 ≤ γ) (hρ : 0 < ρ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (η : NeuronConfig (RegularTreeVertex d))
    {A : Set (NeuronClockSample (RegularTreeVertex d))}
    (hA : MeasurableSet[MeasurableSpace.comap (neuronBefore γ s) inferInstance] A) :
    ∫ ω in A, nuRho hd ρ (neuronProcess (regularTreeGraph d) w γ η ω (s + t))
        ∂(neuronGraphicalMeasure (RegularTreeVertex d)) ≤
      (phiGamma hd w γ ρ) ^ t *
        ∫ ω in A, nuRho hd ρ (neuronProcess (regularTreeGraph d) w γ η ω s)
          ∂(neuronGraphicalMeasure (RegularTreeVertex d)) := by
  let V := RegularTreeVertex d
  let G := regularTreeGraph d
  let P := neuronGraphicalMeasure V
  have hdeg : ∀ v : V, G.degree v ≤ d := fun v ↦ (degree_regularTreeGraph d v).le
  obtain ⟨B, hB, rfl⟩ := hA
  have hA_meas : MeasurableSet (neuronBefore γ s ⁻¹' B) := (measurable_neuronBefore γ s) hB
  let X (ω : NeuronClockSample V) : NeuronConfig V :=
    neuronProcess G w γ η (neuronBefore γ s ω) s
  let Y (ω : NeuronClockSample V) : NeuronClockSample V := neuronRestart γ s ω
  let E (ξ : NeuronConfig V) : Set (NeuronClockSample V) :=
    (neuronBefore γ s ⁻¹' B) ∩ {ω | X ω = ξ}
  have hE_pre (ξ : NeuronConfig V) : E ξ = neuronBefore γ s ⁻¹'
      (B ∩ {ω' | neuronProcess G w γ η ω' s = ξ}) := by
    ext ω; rfl
  have hE_base_meas (ξ : NeuronConfig V) :
      MeasurableSet (B ∩ {ω' | neuronProcess G w γ η ω' s = ξ}) := by
    refine hB.inter ?_
    have hm : Measurable fun ω' ↦ decide (neuronProcess G w γ η ω' s = ξ) :=
      measurable_comp_neuronProcess G w γ η s fun ζ ↦ decide (ζ = ξ)
    have hpre : {ω' | neuronProcess G w γ η ω' s = ξ} =
        (fun ω' ↦ decide (neuronProcess G w γ η ω' s = ξ)) ⁻¹' {true} := by ext ω'; simp
    rw [hpre]; exact hm (measurableSet_singleton true)
  have hE_meas (ξ : NeuronConfig V) : MeasurableSet (E ξ) := by
    rw [hE_pre]; exact (measurable_neuronBefore γ s) (hE_base_meas ξ)
  have hE_disj : Pairwise (Disjoint on E) := fun ξ₁ ξ₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hE_union : (⋃ ξ : NeuronConfig V, E ξ) = neuronBefore γ s ⁻¹' B := by
    ext ω; simp [E]
  have hX_ae : ∀ᵐ ω ∂P, X ω = neuronProcess G w γ η ω s :=
    (ae_neuronProcess_eq_neuronBefore G w γ hs).mono fun ω h ↦ h η s le_rfl
  have hadd_ae : ∀ᵐ ω ∂P,
      nuRho hd ρ (neuronProcess G w γ η ω (s + t)) =
        nuRho hd ρ (neuronProcess G w γ (X ω) (Y ω) t) := by
    filter_upwards [ae_neuronProcess_add_eq_neuronRestart G w hdeg hγ hs ht, hX_ae] with ω h1 h2
    rw [h2, h1 η]
  have hmp_Y : MeasurePreserving Y P P := measurePreserving_neuronRestart γ s
  have hpiece_lint (ξ : NeuronConfig V) :
      ∫⁻ ω in E ξ, ENNReal.ofReal (nuRho hd ρ (neuronProcess G w γ ξ (Y ω) t)) ∂P =
        P (E ξ) * ∫⁻ ω', ENNReal.ofReal (nuRho hd ρ (neuronProcess G w γ ξ ω' t)) ∂P := by
    let ind : NeuronClockSample V → ℝ := (E ξ).indicator fun _ ↦ 1
    let rhs : NeuronClockSample V → ℝ := fun ω ↦
      nuRho hd ρ (neuronProcess G w γ ξ (Y ω) t)
    have hind_meas : Measurable ind := measurable_const.indicator (hE_meas ξ)
    have hrhs_meas : Measurable rhs :=
      (measurable_comp_neuronProcess G w γ ξ t (nuRho hd ρ)).comp (measurable_neuronRestart γ s)
    have hX_ind : IndepFun ind rhs P := by
      have hind_eq : ind = ((B ∩ {ω' | neuronProcess G w γ η ω' s = ξ}).indicator fun _ ↦ (1 : ℝ))
          ∘ neuronBefore γ s := by
        funext ω
        by_cases hω : ω ∈ E ξ
        · have hω' : neuronBefore γ s ω ∈ B ∩ {ω' | neuronProcess G w γ η ω' s = ξ} := by
            rwa [hE_pre] at hω
          simp [ind, hω, hω']
        · have hω' : neuronBefore γ s ω ∉ B ∩ {ω' | neuronProcess G w γ η ω' s = ξ} := by
            rwa [hE_pre] at hω
          simp [ind, hω, hω']
      have hrhs_eq : rhs = (fun ω' ↦ nuRho hd ρ (neuronProcess G w γ ξ ω' t)) ∘
          neuronRestart γ s := rfl
      rw [hind_eq, hrhs_eq]
      exact (indepFun_neuronBefore_neuronRestart (V := V) γ s).comp
        (measurable_const.indicator (hE_base_meas ξ))
        (measurable_comp_neuronProcess G w γ ξ t (nuRho hd ρ))
    have hint_rhs : Integrable rhs P := by
      have hm := (measurable_comp_neuronProcess G w γ ξ t (nuRho hd ρ)).aestronglyMeasurable
        (μ := Measure.map Y P)
      exact (integrable_map_measure hm hmp_Y.measurable.aemeasurable).mp
        (by rw [hmp_Y.map_eq]; exact integrable_nuRho_neuronProcess hd w hγ hρ ξ ht)
    have hmul_int : ∫ ω in E ξ, rhs ω ∂P = P.real (E ξ) *
        ∫ ω', nuRho hd ρ (neuronProcess G w γ ξ ω' t) ∂P := by
      have hmul : ∫ ω in E ξ, rhs ω ∂P = ∫ ω, (ind * rhs) ω ∂P := by
        rw [← integral_indicator (hE_meas ξ)]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        by_cases hω : ω ∈ E ξ <;> simp [ind, hω]
      rw [hmul, hX_ind.integral_mul_eq_mul_integral hind_meas.aestronglyMeasurable
        hrhs_meas.aestronglyMeasurable]
      have h1 : ∫ ω, ind ω ∂P = P.real (E ξ) := by
        simp [ind, integral_indicator_const _ (hE_meas ξ)]
      have h2 : ∫ ω, rhs ω ∂P = ∫ ω', nuRho hd ρ (neuronProcess G w γ ξ ω' t) ∂P := by
        dsimp only [rhs]
        have hm := (measurable_comp_neuronProcess G w γ ξ t
          (nuRho hd ρ)).aestronglyMeasurable (μ := Measure.map Y P)
        exact (integral_map hmp_Y.measurable.aemeasurable hm).symm.trans (by rw [hmp_Y.map_eq])
      rw [h1, h2]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs.integrableOn
      (ae_of_all _ fun _ ↦ nuRho_nonneg hd hρ.le _),
      ← ofReal_integral_eq_lintegral_ofReal (integrable_nuRho_neuronProcess hd w hγ hρ ξ ht)
      (ae_of_all _ fun _ ↦ nuRho_nonneg hd hρ.le _),
      hmul_int, ENNReal.ofReal_mul measureReal_nonneg,
      Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P (E ξ))]
  have hlint_le :
      ∫⁻ ω in neuronBefore γ s ⁻¹' B,
          ENNReal.ofReal (nuRho hd ρ (neuronProcess G w γ η ω (s + t))) ∂P ≤
        ENNReal.ofReal ((phiGamma hd w γ ρ) ^ t) *
          ∫⁻ ω in neuronBefore γ s ⁻¹' B,
            ENNReal.ofReal (nuRho hd ρ (neuronProcess G w γ η ω s)) ∂P := by
    have hLHS : ∫⁻ ω in neuronBefore γ s ⁻¹' B,
          ENNReal.ofReal (nuRho hd ρ (neuronProcess G w γ η ω (s + t))) ∂P =
        ∑' ξ : NeuronConfig V, P (E ξ) *
          ∫⁻ ω', ENNReal.ofReal (nuRho hd ρ (neuronProcess G w γ ξ ω' t)) ∂P := by
      rw [lintegral_congr_ae (ae_restrict_of_ae (hadd_ae.mono fun ω h ↦ congrArg ENNReal.ofReal h)),
        ← hE_union, lintegral_iUnion hE_meas hE_disj]
      refine tsum_congr fun ξ ↦ ?_
      rw [← hpiece_lint ξ]
      exact setLIntegral_congr_fun (hE_meas ξ) fun ω hω ↦ by rw [show X ω = ξ from hω.2]
    have hRHS : ∫⁻ ω in neuronBefore γ s ⁻¹' B,
          ENNReal.ofReal (nuRho hd ρ (neuronProcess G w γ η ω s)) ∂P =
        ∑' ξ : NeuronConfig V, P (E ξ) * ENNReal.ofReal (nuRho hd ρ ξ) := by
      have hX_ae' : (fun ω ↦ ENNReal.ofReal (nuRho hd ρ (neuronProcess G w γ η ω s))) =ᵐ[P]
          fun ω ↦ ENNReal.ofReal (nuRho hd ρ (X ω)) :=
        hX_ae.mono fun ω h ↦ by dsimp only; rw [h]
      rw [lintegral_congr_ae (ae_restrict_of_ae hX_ae'),
        ← hE_union, lintegral_iUnion hE_meas hE_disj]
      refine tsum_congr fun ξ ↦ ?_
      rw [setLIntegral_congr_fun (hE_meas ξ) fun ω hω ↦ by rw [show X ω = ξ from hω.2],
        setLIntegral_const, mul_comm]
    rw [hLHS, hRHS, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun ξ ↦ ?_
    have hmom : ∫⁻ ω', ENNReal.ofReal (nuRho hd ρ (neuronProcess G w γ ξ ω' t)) ∂P ≤
        ENNReal.ofReal ((phiGamma hd w γ ρ) ^ t * nuRho hd ρ ξ) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_nuRho_neuronProcess hd w hγ hρ ξ ht)
        (ae_of_all _ fun _ ↦ nuRho_nonneg hd hρ.le _)]
      exact ENNReal.ofReal_le_ofReal (integral_nuRho_neuronProcess_le hd w hγ hρ ξ ht)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (phiGamma_pos hd w γ ρ).le t)] at hmom
    calc P (E ξ) * ∫⁻ ω', ENNReal.ofReal (nuRho hd ρ (neuronProcess G w γ ξ ω' t)) ∂P
        ≤ P (E ξ) * (ENNReal.ofReal ((phiGamma hd w γ ρ) ^ t) *
            ENNReal.ofReal (nuRho hd ρ ξ)) := mul_le_mul_right hmom _
      _ = ENNReal.ofReal ((phiGamma hd w γ ρ) ^ t) * (P (E ξ) * ENNReal.ofReal (nuRho hd ρ ξ)) := by
          ring
  have hint_st := (integrable_nuRho_neuronProcess hd w hγ hρ η (add_nonneg hs ht)).integrableOn
    (s := neuronBefore γ s ⁻¹' B)
  have hint_s := (integrable_nuRho_neuronProcess hd w hγ hρ η hs).integrableOn
    (s := neuronBefore γ s ⁻¹' B)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_st (ae_of_all _ fun _ ↦ nuRho_nonneg hd hρ.le _),
    ← ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ fun _ ↦ nuRho_nonneg hd hρ.le _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (phiGamma_pos hd w γ ρ).le t)] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (phiGamma_pos hd w γ ρ).le t)
    (setIntegral_nonneg hA_meas fun _ _ ↦ nuRho_nonneg hd hρ.le _))).mp hlint_le

/-- Discrete-time supermartingale `M_n = ν_{ρ_*}(ξ_n^{e_o}) / (φ_γ(ρ_*))^n` from the proof of
Proposition 1 (`\label{Prop1}`). -/
theorem supermartingale_nuRho_div_pow {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] {γ : ℝ} (hγ : 0 ≤ γ) :
    Supermartingale
      (fun (n : ℕ) (ω : NeuronClockSample (RegularTreeVertex d)) ↦
        nuRho hd (rhoStar hd w)
          (neuronProcess (regularTreeGraph d) w γ (unitConfig (regularTreeRoot d))
            (neuronBefore γ (n : ℝ) ω) (n : ℝ)) /
          (phiGamma hd w γ (rhoStar hd w)) ^ n)
      (neuronNatFiltration hγ)
      (neuronGraphicalMeasure (RegularTreeVertex d)) := by
  let V := RegularTreeVertex d
  let G := regularTreeGraph d
  let P := neuronGraphicalMeasure V
  let ρ := rhoStar hd w
  let φ := phiGamma hd w γ ρ
  have hρ : 0 < ρ := rhoStar_pos hd w
  have hφ : 0 < φ := phiGamma_pos hd w γ ρ
  refine supermartingale_of_setIntegral_succ_le ?_ ?_ ?_
  · intro n
    exact (((measurable_comp_neuronProcess G w γ (unitConfig (regularTreeRoot d)) (n : ℝ)
      (nuRho hd ρ)).comp (Measurable.of_comap_le le_rfl)).div measurable_const).stronglyMeasurable
  · intro n
    have hcongr : (fun ω ↦ nuRho hd ρ (neuronProcess G w γ (unitConfig (regularTreeRoot d)) ω
          (n : ℝ)) / φ ^ n) =ᵐ[P]
        fun ω ↦ nuRho hd ρ (neuronProcess G w γ (unitConfig (regularTreeRoot d))
          (neuronBefore γ (n : ℝ) ω) (n : ℝ)) / φ ^ n :=
      (ae_neuronProcess_eq_neuronBefore G w γ (Nat.cast_nonneg n)).mono fun ω h ↦ by
        dsimp only; rw [h (unitConfig (regularTreeRoot d)) (n : ℝ) le_rfl]
    exact ((integrable_nuRho_neuronProcess hd w hγ hρ (unitConfig (regularTreeRoot d))
      (Nat.cast_nonneg n)).div_const (φ ^ n)).congr hcongr
  · intro n A hA
    have hA_meas : MeasurableSet A := (neuronNatFiltration hγ).le n A hA
    have hcongr_n : ∀ᵐ ω ∂P,
        nuRho hd ρ (neuronProcess G w γ (unitConfig (regularTreeRoot d))
          (neuronBefore γ (n : ℝ) ω) (n : ℝ)) =
        nuRho hd ρ (neuronProcess G w γ (unitConfig (regularTreeRoot d)) ω (n : ℝ)) :=
      (ae_neuronProcess_eq_neuronBefore G w γ (Nat.cast_nonneg n)).mono
        fun ω h ↦ congrArg (nuRho hd ρ) (h (unitConfig (regularTreeRoot d)) (n : ℝ) le_rfl)
    have hcongr_n1 : ∀ᵐ ω ∂P,
        nuRho hd ρ (neuronProcess G w γ (unitConfig (regularTreeRoot d))
          (neuronBefore γ ((n + 1 : ℕ) : ℝ) ω) ((n + 1 : ℕ) : ℝ)) =
        nuRho hd ρ (neuronProcess G w γ (unitConfig (regularTreeRoot d)) ω ((n : ℝ) + 1)) := by
      have h := ae_neuronProcess_eq_neuronBefore G w γ (Nat.cast_nonneg (n + 1))
      filter_upwards [h] with ω hω
      simpa only [Nat.cast_add, Nat.cast_one] using
        congrArg (nuRho hd ρ) (hω (unitConfig (regularTreeRoot d)) ((n + 1 : ℕ) : ℝ) le_rfl)
    rw [integral_div, integral_div,
      setIntegral_congr_ae hA_meas (hcongr_n1.mono fun _ h _ ↦ h),
      setIntegral_congr_ae hA_meas (hcongr_n.mono fun _ h _ ↦ h)]
    have hstep := setIntegral_nuRho_neuronProcess_add_le hd w hγ hρ
      (Nat.cast_nonneg n) zero_le_one (unitConfig (regularTreeRoot d)) hA
    rw [Real.rpow_one] at hstep
    rw [pow_succ', div_le_div_iff₀ (mul_pos hφ (pow_pos hφ n)) (pow_pos hφ n)]
    calc (∫ ω in A, nuRho hd ρ (neuronProcess G w γ (unitConfig (regularTreeRoot d)) ω
            ((n : ℝ) + 1)) ∂P) * φ ^ n
        ≤ (φ * ∫ ω in A, nuRho hd ρ (neuronProcess G w γ (unitConfig (regularTreeRoot d)) ω
            (n : ℝ)) ∂P) * φ ^ n := mul_le_mul_of_nonneg_right hstep (pow_pos hφ n).le
      _ = (∫ ω in A, nuRho hd ρ (neuronProcess G w γ (unitConfig (regularTreeRoot d)) ω
            (n : ℝ)) ∂P) * (φ * φ ^ n) := by ring

private lemma sqrt_bound_nonneg {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] :
    0 ≤ 2 * Real.sqrt ((w1 hd w : ℝ) * (w2 hd w : ℝ) * ((d : ℝ) - 1)) - 1 := by
  have hw1 : (1 : ℝ) ≤ (w1 hd w : ℝ) := by exact_mod_cast one_le_w1 hd w
  have hw2 : (1 : ℝ) ≤ (w2 hd w : ℝ) := by exact_mod_cast one_le_w2 hd w
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hprod1 : (1 : ℝ) ≤ (w1 hd w : ℝ) * (w2 hd w : ℝ) * ((d : ℝ) - 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hw1 hw2) hd1
  have hsq : 1 ≤ Real.sqrt ((w1 hd w : ℝ) * (w2 hd w : ℝ) * ((d : ℝ) - 1)) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    nlinarith
  linarith

/-- Almost sure discrete-time convergence `ν_{ρ_*}(ξ_n^{e_o}) → 0` when
`γ > 2√(w₁ w₂ (d - 1)) - 1`. -/
theorem ae_tendsto_nuRho_atTop_zero {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] {γ : ℝ}
    (hγ : 2 * Real.sqrt ((w1 hd w : ℝ) * (w2 hd w : ℝ) * ((d : ℝ) - 1)) - 1 < γ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure (RegularTreeVertex d)),
      Tendsto (fun n : ℕ ↦ nuRho hd (rhoStar hd w)
        (neuronProcess (regularTreeGraph d) w γ (unitConfig (regularTreeRoot d)) ω (n : ℝ)))
        atTop (𝓝 0) := by
  let V := RegularTreeVertex d
  let G := regularTreeGraph d
  let P := neuronGraphicalMeasure V
  let ρ := rhoStar hd w
  let φ := phiGamma hd w γ ρ
  have hρ : 0 < ρ := rhoStar_pos hd w
  have hφ_pos : 0 < φ := phiGamma_pos hd w γ ρ
  have hφ_lt : φ < 1 := phiGamma_rhoStar_lt_one hd w hγ
  have hγ_nn : 0 ≤ γ := (sqrt_bound_nonneg hd w).trans hγ.le
  have hae_eps (k : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ (n : ℕ) in atTop,
      nuRho hd ρ (neuronProcess G w γ (unitConfig (regularTreeRoot d)) ω (n : ℝ)) <
        1 / ((k : ℝ) + 1) := by
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := div_pos one_pos (by positivity)
    let E (n : ℕ) : Set (NeuronClockSample V) :=
      {ω | ε ≤ nuRho hd ρ (neuronProcess G w γ (unitConfig (regularTreeRoot d)) ω (n : ℝ))}
    have hsum : ∑' n : ℕ, P (E n) ≠ ∞ := by
      have hterm (n : ℕ) : P (E n) ≤ ENNReal.ofReal (ε⁻¹ * φ ^ n) := by
        have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
          (f := fun ω ↦ nuRho hd ρ (neuronProcess G w γ (unitConfig (regularTreeRoot d)) ω (n : ℝ)))
          (ae_of_all _ fun _ ↦ nuRho_nonneg hd hρ.le _)
          (integrable_nuRho_neuronProcess hd w hγ_nn hρ (unitConfig (regularTreeRoot d))
            (Nat.cast_nonneg n)) ε
        have hmom := integral_nuRho_neuronProcess_le hd w hγ_nn hρ (unitConfig (regularTreeRoot d))
          (Nat.cast_nonneg n)
        rw [nuRho_unitConfig_root, mul_one, Real.rpow_natCast] at hmom
        have hreal : P.real (E n) ≤ ε⁻¹ * φ ^ n := by
          rw [inv_mul_eq_div, le_div_iff₀' hε]
          exact hmarkov.trans hmom
        rw [← ENNReal.ofReal_toReal (measure_ne_top P (E n))]
        exact ENNReal.ofReal_le_ofReal hreal
      have hgeom : Summable fun n : ℕ ↦ ε⁻¹ * φ ^ n :=
        (summable_geometric_of_lt_one hφ_pos.le hφ_lt).mul_left ε⁻¹
      have hfin : (∑' n : ℕ, ENNReal.ofReal (ε⁻¹ * φ ^ n)) < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (inv_nonneg.mpr hε.le)
          (pow_nonneg hφ_pos.le n)) hgeom]
        exact ENNReal.ofReal_lt_top
      exact (lt_of_le_of_lt (tsum_le_tsum hterm) hfin).ne
    have hbc := measure_limsup_atTop_eq_zero hsum
    have hcomp : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := by
      rw [ae_iff]; convert hbc using 2; ext ω; simp
    filter_upwards [hcomp] with ω hω
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
    have hnot : ¬ ∀ i : ℕ, ∃ j ≥ i, ω ∈ E j := by
      intro hall
      exact hω (Set.mem_iInter.mpr fun i ↦ by
        obtain ⟨j, hj, hEj⟩ := hall i
        exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hEj⟩⟩)
    push Not at hnot
    obtain ⟨N, hN⟩ := hnot
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ not_le.mp (hN n hn)⟩
  filter_upwards [ae_all_iff.mpr hae_eps] with ω hall
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  have h1k : 1 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hk' : ε⁻¹ < (k : ℝ) + 1 := by linarith
    have := (inv_lt_iff_one_lt_mul₀ hε).mp hk'
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hall k)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (nuRho_nonneg hd hρ.le _)]
  exact (hN n hn).trans h1k

private lemma boxNeuronProcess_ge_one_of_no_self_spike_or_leak0 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ)
    {γ : ℝ} (W : Finset V) (o : V) {ξ : NeuronConfig V} (hξ : 1 ≤ ξ o)
    (ω : NeuronClockSample V) {u : ℝ}
    (hsp0 : renewalCountNat streamCoord u.toNNReal (ω (.inl o)) = 0)
    (hlk0 : renewalCountNat streamCoord (γ * u).toNNReal (ω (.inr (o, 0))) = 0) :
    1 ≤ boxNeuronProcess G w γ W ξ ω u o := by
  have hfold : ∀ (l : List (NeuronClockIndex V × ℕ)) (ζ : NeuronConfig V),
      1 ≤ ζ o →
      (∀ p ∈ l, p.1 ≠ .inl o ∧ p.1 ≠ .inr (o, 0)) →
      1 ≤ (l.foldl (applyBoxEvent G w W) ζ) o := by
    intro l
    induction l with
    | nil => exact fun _ h _ ↦ h
    | cons p l ih =>
      intro ζ hζ hno
      have hp := hno p List.mem_cons_self
      refine ih _ ?_ fun q hq ↦ hno q (List.mem_cons_of_mem _ hq)
      rcases p with ⟨i | ⟨i, k⟩, n⟩
      · rw [applyBoxEvent_inl, spikeJumpOn_apply]
        have hne : i ≠ o := fun h ↦ hp.1 (by simp [h])
        split_ifs <;> try omega
        exact absurd ‹o = i›.symm hne
      · rw [applyBoxEvent_inr, leakJump_apply]
        by_cases hio : o = i
        · subst hio
          have hk0 : k ≠ 0 := fun h ↦ hp.2 (by simp [h])
          split_ifs <;> omega
        · simp only [hio, and_false, ↓reduceIte]; exact hζ
  rw [boxNeuronProcess_def]
  refine hfold _ ξ hξ fun p hp ↦ ?_
  have hpE : p ∈ boxSpikeEvents W ω u ∪ boxLeakEvents G w γ W ξ ω u :=
    (let _ := neuronEventLinearOrder γ ω; ((boxSpikeEvents W ω u ∪
      boxLeakEvents G w γ W ξ ω u).mem_sort (· ≤ ·)).mp hp)
  rcases Finset.mem_union.mp hpE with hpS | hpL
  · obtain ⟨i, _, n, hn, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hpS
    refine ⟨fun h ↦ ?_, by simp⟩
    have hi : i = o := Sum.inl.inj h
    subst hi; omega
  · obtain ⟨i, _, k, _, n, hn, rfl, _⟩ := (mem_boxLeakEvents_iff G w).mp hpL
    refine ⟨by simp, fun h ↦ ?_⟩
    have hik : (i, k) = (o, 0) := Sum.inr.inj h
    rcases Prod.mk.inj hik with ⟨rfl, rfl⟩
    omega

/-- **Proposition 1 (`\label{Prop1}`)** local extinction: whenever
`γ > 2√(w₁ w₂ (d - 1)) - 1`, the process on `regularTreeGraph d` dies out locally a.s. -/
theorem probLocalSurvival_eq_zero_of_gt {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] {γ : ℝ}
    (hγ : 2 * Real.sqrt ((w1 hd w : ℝ) * (w2 hd w : ℝ) * ((d : ℝ) - 1)) - 1 < γ) :
    probLocalSurvival (regularTreeGraph d) w γ (regularTreeRoot d) = 0 := by
  let V := RegularTreeVertex d
  let G := regularTreeGraph d
  let o := regularTreeRoot d
  let P := neuronGraphicalMeasure V
  let ρ := rhoStar hd w
  let φ := phiGamma hd w γ ρ
  have hρ : 0 < ρ := rhoStar_pos hd w
  have hφ_pos : 0 < φ := phiGamma_pos hd w γ ρ
  have hφ_lt : φ < 1 := phiGamma_rhoStar_lt_one hd w hγ
  have hdeg : ∀ v : V, G.degree v ≤ d := fun v ↦ (degree_regularTreeGraph d v).le
  have hγ_nn : 0 ≤ γ := (sqrt_bound_nonneg hd w).trans hγ.le
  -- Step 1: survival-hold event on `(0, 1]` has positive probability `p₀ = exp(-(1 + γ))`.
  let Hold : Set (NeuronClockSample V) :=
    {ω | renewalCountNat streamCoord (1 : ℝ≥0) (ω (.inl o)) = 0 ∧
      renewalCountNat streamCoord γ.toNNReal (ω (.inr (o, 0))) = 0}
  have hHold_meas : MeasurableSet Hold :=
    ((measurable_renewalCountNat measurable_streamCoord 1).comp
      (measurable_pi_apply (Sum.inl o : NeuronClockIndex V)) (measurableSet_singleton 0)).inter
    ((measurable_renewalCountNat measurable_streamCoord γ.toNNReal).comp
      (measurable_pi_apply (Sum.inr (o, 0) : NeuronClockIndex V)) (measurableSet_singleton 0))
  let p₀ : ℝ := Real.exp (-(1 + γ))
  have hp₀_pos : 0 < p₀ := Real.exp_pos _
  have hHold_prob : P.real Hold = p₀ := by
    have hind : iIndepFun (fun (c : NeuronClockIndex V) (ω : NeuronClockSample V) ↦ ω c) P := by
      dsimp only [P]; rw [neuronGraphicalMeasure_def]
      exact iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
    have hne_c : (Sum.inl o : NeuronClockIndex V) ≠ Sum.inr (o, 0) := by simp
    have hind2 : IndepFun (fun ω : NeuronClockSample V ↦ ω (.inl o))
        (fun ω : NeuronClockSample V ↦ ω (.inr (o, 0))) P := hind.indepFun hne_c
    have hmeas1 : MeasurableSet {w : ℕ → ℝ | renewalCountNat streamCoord (1 : ℝ≥0) w = 0} :=
      (measurable_renewalCountNat measurable_streamCoord 1) (measurableSet_singleton 0)
    have hmeas2 : MeasurableSet {w : ℕ → ℝ | renewalCountNat streamCoord γ.toNNReal w = 0} :=
      (measurable_renewalCountNat measurable_streamCoord γ.toNNReal) (measurableSet_singleton 0)
    have hpre : Hold = ((fun ω : NeuronClockSample V ↦ ω (.inl o)) ⁻¹'
        {w | renewalCountNat streamCoord (1 : ℝ≥0) w = 0}) ∩
        ((fun ω : NeuronClockSample V ↦ ω (.inr (o, 0))) ⁻¹'
        {w | renewalCountNat streamCoord γ.toNNReal w = 0}) := rfl
    have hprod := hind2.measure_inter_preimage_eq_mul _ _ hmeas1 hmeas2
    rw [← hpre] at hprod
    have hcount_zero (a : ℝ≥0) (c : NeuronClockIndex V) :
        P.real ((fun ω : NeuronClockSample V ↦ ω c) ⁻¹'
          {w | renewalCountNat streamCoord a w = 0}) = Real.exp (-(a : ℝ)) := by
      have hmp := measurePreserving_eval_infinitePi
        (fun _ : NeuronClockIndex V ↦ poissonStreamMeasure) c
      have hm : MeasurableSet {w : ℕ → ℝ | renewalCountNat streamCoord a w = 0} :=
        (measurable_renewalCountNat measurable_streamCoord a) (measurableSet_singleton 0)
      have hreal : P.real ((fun ω : NeuronClockSample V ↦ ω c) ⁻¹'
          {w | renewalCountNat streamCoord a w = 0}) =
          poissonStreamMeasure.real {w | renewalCountNat streamCoord a w = 0} := by
        dsimp only [P]; rw [neuronGraphicalMeasure_def, Measure.real_def,
          hmp.measure_preimage hm.nullMeasurableSet, ← Measure.real_def]
      rw [hreal]
      have hind_s : iIndepFun streamCoord poissonStreamMeasure := by
        let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
        rw [poissonStreamMeasure_def]
        exact iIndepFun_infinitePi (X := fun _ x ↦ Real.toNNReal x) fun _ ↦ measurable_real_toNNReal
      have hlaw : ∀ k, HasLaw (fun w ↦ (streamCoord k w : ℝ)) (expMeasure (1 : ℝ≥0))
          poissonStreamMeasure := fun k ↦ by
        let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
        have hev : HasLaw (fun w : ℕ → ℝ ↦ w k) (expMeasure 1) poissonStreamMeasure :=
          ⟨(measurable_pi_apply k).aemeasurable, by
            rw [poissonStreamMeasure_def, Measure.infinitePi_map_eval]⟩
        exact hev.congr <|
          (ae_pos_of_hasLaw_expMeasure hev).mono fun w hw ↦ Real.coe_toNNReal (w k) hw.le
      rw [measureReal_renewalCountNat_eq_of_expMeasure hind_s hlaw]
      simp
    rw [Measure.real_def, hprod, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
      hcount_zero 1 (.inl o), hcount_zero γ.toNNReal (.inr (o, 0)),
      ← Real.exp_add, NNReal.coe_one, Real.coe_toNNReal γ hγ_nn]
    congr 1; ring
  -- Step 2: dyadic hitting set `B n` on `[n, n + 1)` satisfies `p₀ * P.real (B n) ≤ φ ^ (n + 1)`.
  let dyad (n m j : ℕ) : ℝ := (n : ℝ) + (j : ℝ) / ((2 : ℝ) ^ m)
  let B_m (n m : ℕ) : Set (NeuronClockSample V) :=
    ⋃ j ∈ Finset.range (2 ^ m),
      {ω | 1 ≤ neuronProcess G w γ (unitConfig o) ω (dyad n m j) o}
  let B (n : ℕ) : Set (NeuronClockSample V) := ⋃ m : ℕ, B_m n m
  have hBm_le (n m : ℕ) : p₀ * P.real (B_m n m) ≤ φ ^ (n + 1) := by
    let hit (j : ℕ) : Set (NeuronClockSample V) :=
      {ω | 1 ≤ neuronProcess G w γ (unitConfig o) (neuronBefore γ (dyad n m j) ω) (dyad n m j) o}
    let F (j : ℕ) : Set (NeuronClockSample V) :=
      hit j ∩ ⋂ i ∈ Finset.range j, (hit i)ᶜ
    have hhit_meas (j : ℕ) : MeasurableSet (hit j) := by
      have hm : Measurable fun ω ↦
          neuronProcess G w γ (unitConfig o) (neuronBefore γ (dyad n m j) ω) (dyad n m j) o :=
        (measurable_comp_neuronProcess G w γ (unitConfig o) (dyad n m j) fun ξ ↦ ξ o).comp
          (measurable_neuronBefore γ (dyad n m j))
      exact hm measurableSet_Ici
    have hF_meas (j : ℕ) : MeasurableSet (F j) :=
      (hhit_meas j).inter (Finset.measurableSet_biInter (Finset.range j) fun i _ ↦
        (hhit_meas i).compl)
    have hF_disj : Set.Pairwise (Finset.range (2 ^ m) : Set ℕ) (Disjoint on F) := by
      intro i _ j _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω hi hj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (Set.mem_iInter₂.mp hj.2 i (Finset.mem_range.mpr hlt)) hi.1
      · exact (Set.mem_iInter₂.mp hi.2 j (Finset.mem_range.mpr hgt)) hj.1
    have hF_union : (⋃ j ∈ Finset.range (2 ^ m), F j) =
        ⋃ j ∈ Finset.range (2 ^ m), hit j := by
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, hFj⟩; exact ⟨j, hj, hFj.1⟩
      · rintro ⟨j, hj, hhitj⟩
        classical
        let j₀ := Nat.find (⟨j, hhitj⟩ : ∃ k, ω ∈ hit k)
        have hj₀_spec : ω ∈ hit j₀ := Nat.find_spec (⟨j, hhitj⟩ : ∃ k, ω ∈ hit k)
        have hj₀_le : j₀ ≤ j := Nat.find_min' _ hhitj
        refine ⟨j₀, lt_of_le_of_lt hj₀_le hj, hj₀_spec, ?_⟩
        simp only [Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff]
        intro i hi
        exact Nat.find_min (⟨j, hhitj⟩ : ∃ k, ω ∈ hit k) hi
    have hBm_eq_ae : P.real (B_m n m) = ∑ j ∈ Finset.range (2 ^ m), P.real (F j) := by
      have hae_eq : ∀ᵐ ω ∂P, (ω ∈ B_m n m) ↔ (ω ∈ ⋃ j ∈ Finset.range (2 ^ m), hit j) := by
        have hforall : ∀ j ∈ Finset.range (2 ^ m), ∀ᵐ ω ∂P,
            neuronProcess G w γ (unitConfig o) (neuronBefore γ (dyad n m j) ω) (dyad n m j) =
            neuronProcess G w γ (unitConfig o) ω (dyad n m j) := fun j _ ↦
          (ae_neuronProcess_eq_neuronBefore G w γ (by positivity)).mono fun ω h ↦ h _ _ le_rfl
        filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hforall] with ω hω
        simp only [B_m, Set.mem_iUnion, hit, Set.mem_ofPred_eq]
        constructor <;> rintro ⟨j, hj, h⟩ <;> exact ⟨j, hj, by simpa [hω j hj] using h⟩
      have hreal_eq : P.real (B_m n m) = P.real (⋃ j ∈ Finset.range (2 ^ m), F j) := by
        rw [hF_union, Measure.real_def, Measure.real_def, measure_congr hae_eq]
      rw [hreal_eq, measureReal_biUnion_finset hF_disj (fun j _ ↦ hF_meas j)]
    -- Independence of `F j` from `neuronRestart γ (dyad n m j) ⁻¹' Hold`.
    let Rj (j : ℕ) : Set (NeuronClockSample V) := neuronRestart γ (dyad n m j) ⁻¹' Hold
    have hRj_meas (j : ℕ) : MeasurableSet (Rj j) := (measurable_neuronRestart γ _) hHold_meas
    have hFj_indep (j : ℕ) : P.real (F j ∩ Rj j) = P.real (F j) * p₀ := by
      have hF_pre : ∃ S, MeasurableSet S ∧ F j = neuronBefore γ (dyad n m j) ⁻¹' S := by
        refine ⟨F j, hF_meas j, ?_⟩
        ext ω
        simp only [Set.mem_preimage, F, hit, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
          Set.mem_compl_iff, Set.mem_ofPred_eq]
        rw [neuronBefore_neuronBefore_of_le hγ_nn le_rfl ω]
        refine and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ ?_
        have hle_dy : dyad n m i ≤ dyad n m j := by
          dsimp only [dyad]
          have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hi.le
          gcongr
        rw [neuronBefore_neuronBefore_of_le hγ_nn hle_dy ω]
      obtain ⟨S, hS, hFeq⟩ := hF_pre
      have hind := indepFun_neuronBefore_neuronRestart (V := V) γ (dyad n m j)
      have hm := hind.measure_inter_preimage_eq_mul S Hold hS hHold_meas
      rw [← hFeq] at hm
      have hmp := measurePreserving_neuronRestart (V := V) γ (dyad n m j)
      have hRj_p : P.real (Rj j) = p₀ := by
        rw [Measure.real_def, hmp.measure_preimage hHold_meas.nullMeasurableSet, ← Measure.real_def,
          hHold_prob]
      rw [Measure.real_def, hm, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, hRj_p]
    -- Almost surely on `F j ∩ Rj j`, `1 ≤ ξ_{n+1}(o)`.
    have hsub_ae : ∀ᵐ ω ∂P, ω ∈ (⋃ j ∈ Finset.range (2 ^ m), F j ∩ Rj j) →
        1 ≤ neuronProcess G w γ (unitConfig o) ω ((n + 1 : ℕ) : ℝ) o := by
      have hgood_j : ∀ j ∈ Finset.range (2 ^ m), ∀ᵐ ω ∂P,
          ω ∈ F j ∩ Rj j →
          1 ≤ neuronProcess G w γ (unitConfig o) ω ((n + 1 : ℕ) : ℝ) o := by
        intro j hj
        have hjlt : j < 2 ^ m := Finset.mem_range.mp hj
        let s := dyad n m j
        let u := ((n + 1 : ℕ) : ℝ) - s
        have hs : 0 ≤ s := by positivity
        have hu_pos : 0 ≤ u := by
          dsimp only [u, s, dyad]
          have hjr : (j : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hjlt.le
          have hdiv : (j : ℝ) / (2 : ℝ) ^ m ≤ 1 := (div_le_one (by positivity)).mpr hjr
          push_cast; linarith
        have hu_le1 : u ≤ 1 := by
          dsimp only [u, s, dyad]
          have : 0 ≤ (j : ℝ) / (2 : ℝ) ^ m := by positivity
          push_cast; linarith
        have hsu : s + u = ((n + 1 : ℕ) : ℝ) := by ring
        have hbef := (ae_neuronProcess_eq_neuronBefore G w γ hs).mono fun ω h ↦
          h (unitConfig o) s le_rfl
        have hrest := (ae_neuronProcess_add_eq_neuronRestart G w hdeg hγ_nn hs hu_pos).mono
          fun ω h ↦ h (unitConfig o)
        have hbox : ∀ ξ : NeuronConfig V, ∀ᵐ ω ∂P,
            ∃ K, ∀ k ≥ K, ∀ r ≤ u,
              boxNeuronProcess G w γ (canonExhaustion V k ∪ ξ.support) ξ (neuronRestart γ s ω) r =
              neuronProcess G w γ ξ (neuronRestart γ s ω) r := fun ξ ↦ by
          have hmp := measurePreserving_neuronRestart (V := V) γ s
          have hae := ae_eventually_boxNeuronProcess_eq_neuronProcess G w hdeg γ ξ u
          exact hmp.quasiMeasurePreserving.ae hae
        filter_upwards [hbef, hrest, ae_all_iff.mpr hbox] with ω hω_bef hω_rest hω_box hmem
        rcases hmem with ⟨hFj, hRj⟩
        rw [← hsu, hω_rest]
        let ξ := neuronProcess G w γ (unitConfig o) ω s
        have hξo : 1 ≤ ξ o := by
          have := hFj.1
          dsimp only [hit, Set.mem_ofPred_eq] at this; rwa [hω_bef] at this
        obtain ⟨K, hK⟩ := hω_box ξ
        rw [← hK K le_rfl u le_rfl]
        have hmono_rc : ∀ (a b : ℝ≥0) (f : ℕ → ℝ), a ≤ b →
            renewalCountNat streamCoord b f = 0 → renewalCountNat streamCoord a f = 0 :=
          fun a b f hab h0 ↦
            Nat.eq_zero_of_le_zero (h0 ▸ monotone_renewalCountNat streamCoord f hab)
        have hu_nn : u.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using hu_le1)
        have hγu_nn : (γ * u).toNNReal ≤ γ.toNNReal :=
          Real.toNNReal_le_toNNReal (by nlinarith)
        exact boxNeuronProcess_ge_one_of_no_self_spike_or_leak0 G w
          (canonExhaustion V K ∪ ξ.support) o hξo
          (neuronRestart γ s ω)
          (hmono_rc _ _ _ hu_nn hRj.1)
          (hmono_rc _ _ _ hγu_nn hRj.2)
      filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hgood_j] with ω hω hmem
      obtain ⟨j, hj, hmemj⟩ := Set.mem_iUnion₂.mp hmem
      exact hω j hj hmemj
    have hdisj_FR :
        Set.Pairwise (Finset.range (2 ^ m) : Set ℕ) (Disjoint on fun j ↦ F j ∩ Rj j) :=
      fun i hi j hj hne ↦ (hF_disj hi hj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hsum_FR : p₀ * P.real (B_m n m) = P.real (⋃ j ∈ Finset.range (2 ^ m), F j ∩ Rj j) := by
      rw [hBm_eq_ae, measureReal_biUnion_finset hdisj_FR (fun j _ ↦ (hF_meas j).inter (hRj_meas j)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hFj_indep j, mul_comm]
    have hle_next : P.real (⋃ j ∈ Finset.range (2 ^ m), F j ∩ Rj j) ≤
        P.real {ω | 1 ≤ neuronProcess G w γ (unitConfig o) ω ((n + 1 : ℕ) : ℝ) o} := by
      have hdiff : P ((⋃ j ∈ Finset.range (2 ^ m), F j ∩ Rj j) \
          {ω | 1 ≤ neuronProcess G w γ (unitConfig o) ω ((n + 1 : ℕ) : ℝ) o}) = 0 := by
        have hcomp : ∀ᵐ ω ∂P, ω ∉ (⋃ j ∈ Finset.range (2 ^ m), F j ∩ Rj j) \
            {ω | 1 ≤ neuronProcess G w γ (unitConfig o) ω ((n + 1 : ℕ) : ℝ) o} := by
          filter_upwards [hsub_ae] with ω hω hmem
          exact hmem.2 (hω hmem.1)
        rw [ae_iff] at hcomp; convert hcomp using 2; ext ω; simp only [Set.mem_ofPred_eq, not_not]
      have hle_m : P (⋃ j ∈ Finset.range (2 ^ m), F j ∩ Rj j) ≤
          P {ω | 1 ≤ neuronProcess G w γ (unitConfig o) ω ((n + 1 : ℕ) : ℝ) o} := by
        calc P (⋃ j ∈ Finset.range (2 ^ m), F j ∩ Rj j)
            ≤ P ({ω | 1 ≤ neuronProcess G w γ (unitConfig o) ω ((n + 1 : ℕ) : ℝ) o} ∪
                ((⋃ j ∈ Finset.range (2 ^ m), F j ∩ Rj j) \
                {ω | 1 ≤ neuronProcess G w γ (unitConfig o) ω ((n + 1 : ℕ) : ℝ) o})) :=
              measure_mono fun ω hω ↦ by
                by_cases h : 1 ≤ neuronProcess G w γ (unitConfig o) ω ((n + 1 : ℕ) : ℝ) o
                · exact Or.inl h
                · exact Or.inr ⟨hω, h⟩
          _ ≤ P {ω | 1 ≤ neuronProcess G w γ (unitConfig o) ω ((n + 1 : ℕ) : ℝ) o} + 0 :=
              (measure_union_le _ _).trans (by rw [hdiff])
          _ = P {ω | 1 ≤ neuronProcess G w γ (unitConfig o) ω ((n + 1 : ℕ) : ℝ) o} := add_zero _
      exact ENNReal.toReal_mono (measure_ne_top P _) hle_m
    have hmarkov : P.real {ω | 1 ≤ neuronProcess G w γ (unitConfig o) ω ((n + 1 : ℕ) : ℝ) o} ≤
        φ ^ (n + 1) := by
      have hsub_nu : {ω | 1 ≤ neuronProcess G w γ (unitConfig o) ω ((n + 1 : ℕ) : ℝ) o} ⊆
          {ω | (1 : ℝ) ≤ nuRho hd ρ (neuronProcess G w γ (unitConfig o) ω ((n + 1 : ℕ) : ℝ))} := by
        intro ω hω
        have h1 : (1 : ℝ) ≤ (neuronProcess G w γ (unitConfig o) ω ((n + 1 : ℕ) : ℝ) o : ℝ) := by
          exact_mod_cast hω
        exact h1.trans (apply_le_nuRho_root hd hρ _)
      have hm := mul_meas_ge_le_integral_of_nonneg (μ := P)
        (f := fun ω ↦ nuRho hd ρ (neuronProcess G w γ (unitConfig o) ω ((n + 1 : ℕ) : ℝ)))
        (ae_of_all _ fun _ ↦ nuRho_nonneg hd hρ.le _)
        (integrable_nuRho_neuronProcess hd w hγ_nn hρ (unitConfig o) (Nat.cast_nonneg (n + 1))) 1
      rw [one_mul] at hm
      have hmom := integral_nuRho_neuronProcess_le hd w hγ_nn hρ (unitConfig o)
        (Nat.cast_nonneg (n + 1))
      rw [nuRho_unitConfig_root, mul_one, Real.rpow_natCast] at hmom
      exact (measureReal_mono hsub_nu).trans (hm.trans hmom)
    rw [hsum_FR]
    exact hle_next.trans hmarkov
  have hBm_mono (n : ℕ) : Monotone (B_m n) := by
    intro m₁ m₂ hm ω hω
    obtain ⟨j, hj, hhit⟩ := Set.mem_iUnion₂.mp hω
    refine Set.mem_iUnion₂.mpr ⟨j * 2 ^ (m₂ - m₁), ?_, ?_⟩
    · rw [Finset.mem_range] at hj ⊢
      calc j * 2 ^ (m₂ - m₁) < 2 ^ m₁ * 2 ^ (m₂ - m₁) :=
            Nat.mul_lt_mul_of_pos_right hj (by positivity)
        _ = 2 ^ (m₁ + (m₂ - m₁)) := (pow_add 2 m₁ (m₂ - m₁)).symm
        _ = 2 ^ m₂ := by rw [Nat.add_sub_cancel' hm]
    · have hdy : dyad n m₂ (j * 2 ^ (m₂ - m₁)) = dyad n m₁ j := by
        dsimp only [dyad]
        push_cast
        have hpow : (2 : ℝ) ^ m₂ = (2 : ℝ) ^ m₁ * (2 : ℝ) ^ (m₂ - m₁) := by
          rw [← pow_add, Nat.add_sub_cancel' hm]
        rw [hpow]
        field_simp
      simpa only [Set.mem_ofPred_eq, hdy] using hhit
  have hB_le (n : ℕ) : P.real (B n) ≤ p₀⁻¹ * φ ^ (n + 1) := by
    have hlim : Tendsto (fun m ↦ P.real (B_m n m)) atTop (𝓝 (P.real (B n))) := by
      simp only [Measure.real_def, B]
      exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
        (tendsto_measure_iUnion_atTop (hBm_mono n))
    refine le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩)
    rw [inv_mul_eq_div, le_div_iff₀' hp₀_pos]
    exact hBm_le n m
  -- Step 3: Borel–Cantelli on `B n` and right-continuity bridge to `neuronLocalSurvivalEvent`.
  have hsum_B : ∑' n : ℕ, P (B n) ≠ ∞ := by
    have hterm (n : ℕ) : P (B n) ≤ ENNReal.ofReal (p₀⁻¹ * φ * φ ^ n) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (B n))]
      exact ENNReal.ofReal_le_ofReal (by
        calc P.real (B n) ≤ p₀⁻¹ * φ ^ (n + 1) := hB_le n
          _ = p₀⁻¹ * φ * φ ^ n := by rw [pow_succ']; ring)
    have hgeom : Summable fun n : ℕ ↦ p₀⁻¹ * φ * φ ^ n :=
      (summable_geometric_of_lt_one hφ_pos.le hφ_lt).mul_left (p₀⁻¹ * φ)
    have hfin : (∑' n : ℕ, ENNReal.ofReal (p₀⁻¹ * φ * φ ^ n)) < ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr hp₀_pos.le) hφ_pos.le)
          (pow_nonneg hφ_pos.le n)) hgeom]
      exact ENNReal.ofReal_lt_top
    exact (lt_of_le_of_lt (tsum_le_tsum hterm) hfin).ne
  have hbc := measure_limsup_atTop_eq_zero hsum_B
  have hae_not_loc : ∀ᵐ ω ∂P, ω ∉ neuronLocalSurvivalEvent G w γ (unitConfig o) o := by
    have hnot_lim : ∀ᵐ ω ∂P, ω ∉ limsup B atTop := by
      rw [ae_iff]; convert hbc using 2; ext ω; simp
    filter_upwards [hnot_lim, ae_rightContinuous_neuronProcess G w hdeg γ]
      with ω hω_lim hrc hloc
    apply hω_lim
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    refine Set.mem_iInter.mpr fun N ↦ ?_
    obtain ⟨t, htN, ht1⟩ := mem_neuronLocalSurvivalEvent_iff.mp hloc (N : ℝ)
    let n : ℕ := ⌊t⌋₊
    have hnN : N ≤ n := Nat.le_floor (by exact_mod_cast htN.le)
    have ht_ge : (n : ℝ) ≤ t := Nat.floor_le ((Nat.cast_nonneg N).trans htN.le)
    have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    obtain ⟨δ, hδ, hconst⟩ := hrc (unitConfig o) t ((Nat.cast_nonneg N).trans htN.le)
    let ε : ℝ := min δ ((n : ℝ) + 1 - t)
    have hε : 0 < ε := lt_min hδ (by linarith)
    obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
    have h2m_gt : ε⁻¹ < (2 : ℝ) ^ m := lt_trans hm (by exact_mod_cast Nat.lt_two_pow_self)
    have hstep : 1 / (2 : ℝ) ^ m < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have := (inv_lt_iff_one_lt_mul₀ hε).mp h2m_gt
      linarith
    let j : ℕ := ⌈(t - (n : ℝ)) * (2 : ℝ) ^ m⌉₊
    have hj_ge : (t - (n : ℝ)) * (2 : ℝ) ^ m ≤ (j : ℝ) := Nat.le_ceil _
    have hj_lt : (j : ℝ) < (t - (n : ℝ)) * (2 : ℝ) ^ m + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by linarith) (by positivity))
    have hdy_ge : t ≤ dyad n m j := by
      dsimp only [dyad]
      have : t - (n : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ m := (le_div_iff₀ (by positivity)).mpr hj_ge
      linarith
    have hdy_lt_eps : dyad n m j < t + ε := by
      dsimp only [dyad]
      have : (j : ℝ) / (2 : ℝ) ^ m < t - (n : ℝ) + 1 / (2 : ℝ) ^ m := by
        rw [div_lt_iff₀ (by positivity)]
        have : (t - (n : ℝ) + 1 / (2 : ℝ) ^ m) * (2 : ℝ) ^ m =
            (t - (n : ℝ)) * (2 : ℝ) ^ m + 1 := by field_simp
        linarith
      linarith
    have hj_lt_2m : j < 2 ^ m := by
      have hdy_lt1 : dyad n m j < (n : ℝ) + 1 :=
        lt_of_lt_of_le hdy_lt_eps (by linarith [min_le_right δ ((n : ℝ) + 1 - t)])
      have hdiv_lt : (j : ℝ) / (2 : ℝ) ^ m < 1 := by dsimp only [dyad] at hdy_lt1; linarith
      have hj_r : (j : ℝ) < (2 : ℝ) ^ m := (div_lt_one (by positivity)).mp hdiv_lt
      exact_mod_cast hj_r
    have hdy_lt_δ : dyad n m j < t + δ :=
      lt_of_lt_of_le hdy_lt_eps (by linarith [min_le_left δ ((n : ℝ) + 1 - t)])
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hnN, Set.mem_iUnion.mpr
      ⟨m, Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt_2m, ?_⟩⟩⟩⟩
    rw [Set.mem_ofPred_eq, hconst (dyad n m j) ⟨hdy_ge, hdy_lt_δ.le⟩]
    exact ht1
  rw [probLocalSurvival_def, Measure.real_def]
  have hzero : P (neuronLocalSurvivalEvent G w γ (unitConfig o) o) = 0 := by
    simpa [ae_iff] using hae_not_loc
  rw [hzero, ENNReal.toReal_zero]

/-- **Proposition 1 (`\label{Prop1}`):** On `regularTreeGraph d` (`d ≥ 2`),
`γ_l ≤ 2√(w₁ w₂ (d - 1)) - 1`. -/
theorem proposition1_gammaLocal_le {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] :
    gammaLocal (regularTreeGraph d) w (regularTreeRoot d) ≤
      2 * Real.sqrt ((w1 hd w : ℝ) * (w2 hd w : ℝ) * ((d : ℝ) - 1)) - 1 := by
  rw [gammaLocal_def]
  have hnn : 0 ≤ 2 * Real.sqrt ((w1 hd w : ℝ) * (w2 hd w : ℝ) * ((d : ℝ) - 1)) - 1 :=
    sqrt_bound_nonneg hd w
  refine Real.sSup_le ?_ hnn
  rintro γ ⟨_, hpos⟩
  by_contra hgt
  have hzero := probLocalSurvival_eq_zero_of_gt hd w (not_le.mp hgt)
  linarith

end Proposition1

end Papers.arxiv_2102_03416

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamín A. Itzá-Ortiz, Raúl
   Villafuerte-Segura, Eduardo Alvarado-Santos, "Delay-dependent and delay-independent stability
   of Cournot duopoly model with tax evasion and time-delay", arXiv:2103.02719 (v1),
   https://arxiv.org/abs/2103.02719, DOI: https://doi.org/10.1016/j.cnsns.2020.105274. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DelayStability
public import Papers.arxiv_2103_02719.GeneralStability
public import Papers.arxiv_2103_02719.Model

import PaperLib.Analysis.ODE.QuarticRouthHurwitz
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Marginal Cost Stability Regimes for the Delayed Cournot Duopoly

This module formalizes Section 3.1 of Itzá-Ortiz, Villafuerte-Segura, and Alvarado-Santos
(`arXiv:2103.02719v1`), specializing the delayed Cournot duopoly under Assumption B
($c_2 = \mu c_1$) and Assumption C ($q_2 = q_1$, $k_2 = k_3 = k_4 = k_1$, $\mu = 1$):

1. **Assumption B specialization, equilibrium, and linearization**:
   `Papers.«arxiv-2103.02719».Duopoly.assumptionB`,
   `Papers.«arxiv-2103.02719».Duopoly.assumptionBEq`, existence and uniqueness of the
   positive-output equilibrium (`Papers.«arxiv-2103.02719».Duopoly.isEquilibrium_assumptionBEq`,
   `Papers.«arxiv-2103.02719».Duopoly.eq_assumptionBEq_of_isEquilibrium`), Fréchet linearization
   `Papers.«arxiv-2103.02719».Duopoly.linMatAB` and `Papers.«arxiv-2103.02719».Duopoly.linMatBB`
   (`Papers.«arxiv-2103.02719».Duopoly.hasFDerivAt_assumptionB`), and exact formulas for
   $\alpha_0, \alpha_1, \beta_0, \beta_1, a, b, c, d, a_{12}, a_0$.
2. **Unconditional zero-delay Hurwitz stability**:
   `Papers.«arxiv-2103.02719».isHurwitzStable_assumptionB_zero_delay` proves
   `(linMatAB + linMatBB).IsHurwitzStable` for all positive parameters
   $(c_1, \mu, s, q_1, q_2, k_1, k_2, k_3, k_4)$ and $\sigma \in (0, 1)$ via the quartic
   Routh–Hurwitz criterion, while
   `Papers.«arxiv-2103.02719».sigma_pos_of_isHurwitzStable_assumptionB` recovers $\sigma > 0$ from
   zero-delay stability and $\sigma \ge 0$.
3. **Marginal-cost stability regimes**:
   - **Regime 1 ($\mu \in (0, 3 - 2\sqrt{2}) \cup (3 + 2\sqrt{2}, \infty)$)**:
     `Papers.«arxiv-2103.02719».isDelayDepStable_of_assumptionB_regime1` proves unconditional
     delay-dependent stability, existence of a positive root $\omega_0 > 0$ of $P(\omega_0) = 0$
     with $Q(\omega_0) > 0$, and an associated critical delay $\tau_0 \in (0, 2\pi/\omega_0)$.
   - **Regime 2 ($\mu \in [3 - 2\sqrt{2}, 3 + 2\sqrt{2}]$, symmetric regime)**:
     `Papers.«arxiv-2103.02719».isDelayIndepStable_of_assumptionB_regime2_symm` proves
     delay-independent stability for arbitrary $k_1, k_2 > 0$ whenever $k_3 = k_4$ and $q_1 = q_2$.
4. **Equal-marginal-cost specialization (Assumption C)**:
   `Papers.«arxiv-2103.02719».Duopoly.assumptionCEq`, equilibrium equivalence, exact polynomial
   coefficients $a_{12}, a_{10}, a_8, a_6, a_4$ with $a_2 = a_0 = 0$
   (`Papers.«arxiv-2103.02719».cournotPoly_assumptionC_eq`), and delay-independent stability
   (`Papers.«arxiv-2103.02719».isDelayIndepStable_assumptionC`).

## Main declarations

* `Papers.«arxiv-2103.02719».Duopoly.assumptionB`,
  `Papers.«arxiv-2103.02719».Duopoly.assumptionBEq`,
  `Papers.«arxiv-2103.02719».Duopoly.isEquilibrium_assumptionBEq`,
  `Papers.«arxiv-2103.02719».Duopoly.eq_assumptionBEq_of_isEquilibrium`,
  `Papers.«arxiv-2103.02719».Duopoly.linMatAB`, `Papers.«arxiv-2103.02719».Duopoly.linMatBB`,
  `Papers.«arxiv-2103.02719».Duopoly.hasFDerivAt_assumptionB`.
* `Papers.«arxiv-2103.02719».regimeAlpha0`, `Papers.«arxiv-2103.02719».regimeAlpha1`,
  `Papers.«arxiv-2103.02719».regimeBeta0`, `Papers.«arxiv-2103.02719».regimeBeta1`,
  `Papers.«arxiv-2103.02719».regimeA`, `Papers.«arxiv-2103.02719».regimeB`,
  `Papers.«arxiv-2103.02719».regimeC`, `Papers.«arxiv-2103.02719».regimeD`,
  `Papers.«arxiv-2103.02719».delayCharQuasipoly_assumptionB_eq`,
  `Papers.«arxiv-2103.02719».cournotPoly_assumptionB_coeff_twelve`,
  `Papers.«arxiv-2103.02719».cournotPoly_assumptionB_coeff_zero`.
* `Papers.«arxiv-2103.02719».sigma_pos_of_isHurwitzStable_assumptionB`,
  `Papers.«arxiv-2103.02719».isHurwitzStable_assumptionB_zero_delay`.
* `Papers.«arxiv-2103.02719».exists_delay_root_re_pos_of_norm_mul_gt_at_zero`,
  `Papers.«arxiv-2103.02719».isDelayDepStable_of_assumptionB_regime1`,
  `Papers.«arxiv-2103.02719».isDelayIndepStable_of_assumptionB_regime2_symm`.
* `Papers.«arxiv-2103.02719».Duopoly.assumptionCEq`,
  `Papers.«arxiv-2103.02719».Duopoly.isEquilibrium_assumptionCEq`,
  `Papers.«arxiv-2103.02719».Duopoly.eq_assumptionCEq_of_isEquilibrium`,
  `Papers.«arxiv-2103.02719».cournotPoly_assumptionC_eq`,
  `Papers.«arxiv-2103.02719».isDelayIndepStable_assumptionC`.

## Source correspondence

- Source file: `arXivCNSNS.tex`, Section 3.1 (lines 697–896):
  - Assumption B and Proposition `\ref{Equilibrium_DelayDep}`:
    `Papers.«arxiv-2103.02719».Duopoly.assumptionB`,
    `Papers.«arxiv-2103.02719».Duopoly.assumptionBEq`,
    `Papers.«arxiv-2103.02719».Duopoly.isEquilibrium_assumptionBEq`,
    `Papers.«arxiv-2103.02719».Duopoly.eq_assumptionBEq_of_isEquilibrium`.
  - Theorem `\ref{Corollary_DelayDep}` parameter formulas and $a_{12}, a_0$:
    `Papers.«arxiv-2103.02719».regimeAlpha0`–`Papers.«arxiv-2103.02719».regimeD`,
    `Papers.«arxiv-2103.02719».delayCharQuasipoly_assumptionB_eq`,
    `Papers.«arxiv-2103.02719».cournotPoly_assumptionB_coeff_twelve`,
    `Papers.«arxiv-2103.02719».cournotPoly_assumptionB_coeff_zero`.
  - Theorem `\ref{Corollary_DelayDep}` Part 1 (delay-dependent regime):
    `Papers.«arxiv-2103.02719».isDelayDepStable_of_assumptionB_regime1`.
  - Theorem `\ref{Corollary_DelayDep}` Part 2 (delay-independent regime, symmetric case):
    `Papers.«arxiv-2103.02719».isDelayIndepStable_of_assumptionB_regime2_symm`.
  - Assumption C, Corollary `\ref{Equilibrium_DelayIndep}`, and
    Corollary `\ref{Corollary_DelayIndep}`:
    `Papers.«arxiv-2103.02719».Duopoly.assumptionCEq`,
    `Papers.«arxiv-2103.02719».Duopoly.isEquilibrium_assumptionCEq`,
    `Papers.«arxiv-2103.02719».Duopoly.eq_assumptionCEq_of_isEquilibrium`,
    `Papers.«arxiv-2103.02719».cournotPoly_assumptionC_eq`,
    `Papers.«arxiv-2103.02719».isDelayIndepStable_assumptionC`.

## Formalization notes

1. In Proposition `\ref{Equilibrium_DelayDep}` (`arXivCNSNS.tex` line 713, `arXiv:2103.02719v1`),
   $z_2^*$ prints $(1 - q_1)/(s q_1)$ instead of $(1 - q_2)/(s q_2)$;
   `Papers.«arxiv-2103.02719».Duopoly.assumptionBEq` uses the exact equilibrium coordinate with
   $q_2$.
2. In Theorem `\ref{Corollary_DelayDep}` (`arXivCNSNS.tex` line 757, `arXiv:2103.02719v1`), the
   parameter $d$ prints denominator $-1 + \sigma$ instead of $1 - \sigma$;
   `Papers.«arxiv-2103.02719».regimeD` uses $1 - \sigma$, which matches
   $B_{10} A_{33} - B_{30} A_{13}$ and Section 4.
3. In Theorem `\ref{Corollary_DelayDep}` (`arXivCNSNS.tex` line 731, `arXiv:2103.02719v1`), the
   delay-independent conclusion for $\mu \in [3 - 2\sqrt{2}, 3 + 2\sqrt{2}]$ requires symmetry when
   $k_3 \ne k_4$ or $q_1 \ne q_2$ (see `Papers/arxiv-2103.02719/README.md`);
   `Papers.«arxiv-2103.02719».isDelayIndepStable_of_assumptionB_regime2_symm` establishes the sharp
   repaired statement for arbitrary $k_1, k_2 > 0$ under $k_3 = k_4$ and $q_1 = q_2$.
-/

@[expose] public section

namespace Papers.arxiv_2103_02719

open Complex Matrix ODE Polynomial Real Set Topology

/-! ### 1. Assumption B Specialization, Equilibrium, and Linearization -/

namespace Duopoly

/-- Cournot duopoly under **Assumption B** ($c_2 = \mu c_1$). -/
noncomputable def assumptionB (c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ) : Duopoly :=
  assumptionA c₁ (μ * c₁) s σ q₁ q₂ k₁ k₂ k₃ k₄

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.assumptionB`. -/
lemma assumptionB_def (c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ) :
    assumptionB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ =
      assumptionA c₁ (μ * c₁) s σ q₁ q₂ k₁ k₂ k₃ k₄ := rfl

/-- Equilibrium point $(x_1^*, x_2^*, z_1^*, z_2^*)$ under Assumption B. -/
noncomputable def assumptionBEq (c₁ μ s σ q₁ q₂ : ℝ) : Fin 4 → ℝ
  | 0 => μ * (1 - σ) / (c₁ * (1 + μ) ^ 2)
  | 1 => (1 - σ) / (c₁ * (1 + μ) ^ 2)
  | 2 => μ / (1 + μ) - (1 - q₁) / (s * q₁)
  | _ => 1 / (1 + μ) - (1 - q₂) / (s * q₂)

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.assumptionBEq`. -/
lemma assumptionBEq_def (c₁ μ s σ q₁ q₂ : ℝ) :
    assumptionBEq c₁ μ s σ q₁ q₂ = fun i ↦ match i with
      | 0 => μ * (1 - σ) / (c₁ * (1 + μ) ^ 2)
      | 1 => (1 - σ) / (c₁ * (1 + μ) ^ 2)
      | 2 => μ / (1 + μ) - (1 - q₁) / (s * q₁)
      | _ => 1 / (1 + μ) - (1 - q₂) / (s * q₂) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
lemma assumptionBEq_zero (c₁ μ s σ q₁ q₂ : ℝ) :
    assumptionBEq c₁ μ s σ q₁ q₂ 0 = μ * (1 - σ) / (c₁ * (1 + μ) ^ 2) := rfl

@[simp, grind =]
lemma assumptionBEq_one (c₁ μ s σ q₁ q₂ : ℝ) :
    assumptionBEq c₁ μ s σ q₁ q₂ 1 = (1 - σ) / (c₁ * (1 + μ) ^ 2) := rfl

@[simp, grind =]
lemma assumptionBEq_two (c₁ μ s σ q₁ q₂ : ℝ) :
    assumptionBEq c₁ μ s σ q₁ q₂ 2 = μ / (1 + μ) - (1 - q₁) / (s * q₁) := rfl

@[simp, grind =]
lemma assumptionBEq_three (c₁ μ s σ q₁ q₂ : ℝ) :
    assumptionBEq c₁ μ s σ q₁ q₂ 3 = 1 / (1 + μ) - (1 - q₂) / (s * q₂) := rfl

/-- Identification of `assumptionBEq` with `assumptionAEq` at $c_2 = \mu c_1$. -/
theorem assumptionBEq_eq_assumptionAEq {c₁ μ s σ q₁ q₂ : ℝ} (hc₁ : c₁ ≠ 0) (hμ : 1 + μ ≠ 0) :
    assumptionBEq c₁ μ s σ q₁ q₂ = assumptionAEq c₁ (μ * c₁) s σ q₁ q₂ := by
  ext i
  fin_cases i
  · change assumptionBEq c₁ μ s σ q₁ q₂ 0 = assumptionAEq c₁ (μ * c₁) s σ q₁ q₂ 0
    simp only [assumptionBEq_zero, assumptionAEq_zero]
    field_simp [hc₁, hμ]
  · change assumptionBEq c₁ μ s σ q₁ q₂ 1 = assumptionAEq c₁ (μ * c₁) s σ q₁ q₂ 1
    simp only [assumptionBEq_one, assumptionAEq_one]
    field_simp [hc₁, hμ]
  · change assumptionBEq c₁ μ s σ q₁ q₂ 2 = assumptionAEq c₁ (μ * c₁) s σ q₁ q₂ 2
    simp only [assumptionBEq_two, assumptionAEq_two]
    field_simp [hc₁, hμ]
  · change assumptionBEq c₁ μ s σ q₁ q₂ 3 = assumptionAEq c₁ (μ * c₁) s σ q₁ q₂ 3
    simp only [assumptionBEq_three, assumptionAEq_three]
    field_simp [hc₁, hμ]

/-- Existence of the Assumption B equilibrium (`Equilibrium_DelayDep`). -/
theorem isEquilibrium_assumptionBEq {c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ}
    (hc₁ : c₁ ≠ 0) (hμ : 1 + μ ≠ 0) (hσ : 1 - σ ≠ 0)
    (hs : s ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    (assumptionB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄).IsEquilibrium
      (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ s * σ * u) (fun _ ↦ c₁) (fun _ ↦ μ * c₁)
      (assumptionBEq c₁ μ s σ q₁ q₂) := by
  have hc : c₁ + μ * c₁ ≠ 0 := by
    rw [show c₁ + μ * c₁ = c₁ * (1 + μ) by ring]
    exact mul_ne_zero hc₁ hμ
  rw [assumptionB_def, assumptionBEq_eq_assumptionAEq hc₁ hμ]
  exact isEquilibrium_assumptionAEq hc hσ hs hq₁ hq₂

/-- Uniqueness of the Assumption B equilibrium in the positive-output region (`x₁ + x₂ ≠ 0`). -/
theorem eq_assumptionBEq_of_isEquilibrium {c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ} {x : Fin 4 → ℝ}
    (hc₁ : c₁ ≠ 0) (hμ : 1 + μ ≠ 0) (hσ0 : σ ≠ 0) (hσ1 : 1 - σ ≠ 0)
    (hs : s ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hk₄ : k₄ ≠ 0)
    (hy : x 0 + x 1 ≠ 0)
    (heq : (assumptionB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄).IsEquilibrium
      (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ s * σ * u) (fun _ ↦ c₁) (fun _ ↦ μ * c₁) x) :
    x = assumptionBEq c₁ μ s σ q₁ q₂ := by
  have hc : c₁ + μ * c₁ ≠ 0 := by
    rw [show c₁ + μ * c₁ = c₁ * (1 + μ) by ring]
    exact mul_ne_zero hc₁ hμ
  rw [assumptionB_def] at heq
  rw [assumptionBEq_eq_assumptionAEq hc₁ hμ]
  exact eq_assumptionAEq_of_isEquilibrium hc hσ0 hσ1 hs hq₁ hq₂ hk₁ hk₂ hk₃ hk₄ hy heq

/-- Instantaneous $4 \times 4$ Jacobian matrix $A$ at the Assumption B equilibrium. -/
noncomputable def linMatAB (c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let D := assumptionB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄
  let x := assumptionBEq c₁ μ s σ q₁ q₂
  let y := (1 - σ) / (c₁ * (1 + μ))
  let p₀ := y⁻¹
  let p₁ := -(y ^ 2)⁻¹
  let p₂ := 2 / y ^ 3
  let F₁' := (1 - q₁) * σ / q₁
  let F₂' := (1 - q₂) * σ / q₂
  let F'' := s * σ
  D.linMatA (x 0) (x 1) p₀ p₁ p₂ F₁' F'' F₂' F'' 0 0

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.linMatAB`. -/
lemma linMatAB_def (c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ) :
    linMatAB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ =
      let D := assumptionB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄
      let x := assumptionBEq c₁ μ s σ q₁ q₂
      let y := (1 - σ) / (c₁ * (1 + μ))
      let p₀ := y⁻¹
      let p₁ := -(y ^ 2)⁻¹
      let p₂ := 2 / y ^ 3
      let F₁' := (1 - q₁) * σ / q₁
      let F₂' := (1 - q₂) * σ / q₂
      let F'' := s * σ
      D.linMatA (x 0) (x 1) p₀ p₁ p₂ F₁' F'' F₂' F'' 0 0 := rfl

/-- Delayed $4 \times 4$ Jacobian matrix $B$ at the Assumption B equilibrium. -/
noncomputable def linMatBB (c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let D := assumptionB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄
  let x := assumptionBEq c₁ μ s σ q₁ q₂
  let y := (1 - σ) / (c₁ * (1 + μ))
  let p₀ := y⁻¹
  let p₁ := -(y ^ 2)⁻¹
  let p₂ := 2 / y ^ 3
  let F₂' := (1 - q₂) * σ / q₂
  let F'' := s * σ
  D.linMatB (x 1) p₀ p₁ p₂ F₂' F''

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.linMatBB`. -/
lemma linMatBB_def (c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ) :
    linMatBB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ =
      let D := assumptionB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄
      let x := assumptionBEq c₁ μ s σ q₁ q₂
      let y := (1 - σ) / (c₁ * (1 + μ))
      let p₀ := y⁻¹
      let p₁ := -(y ^ 2)⁻¹
      let p₂ := 2 / y ^ 3
      let F₂' := (1 - q₂) * σ / q₂
      let F'' := s * σ
      D.linMatB (x 1) p₀ p₁ p₂ F₂' F'' := rfl

/-- Fréchet linearization of the delayed Cournot gradient system under Assumption B at its
equilibrium `assumptionBEq c₁ μ s σ q₁ q₂`. -/
theorem hasFDerivAt_assumptionB {c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ}
    (hc₁ : c₁ ≠ 0) (hμ : 1 + μ ≠ 0) (hσ : 1 - σ ≠ 0)
    (hs : s ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    HasFDerivAt (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
        (assumptionB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄).delayRHS
          (fun t ↦ -(t ^ 2)⁻¹) (fun u ↦ s * σ * u) (fun _ ↦ c₁) (fun _ ↦ μ * c₁) v.1 v.2)
      ((mulVecCLM (linMatAB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄)).comp
          (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)) +
        (mulVecCLM (linMatBB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄)).comp
          (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)))
      (assumptionBEq c₁ μ s σ q₁ q₂, assumptionBEq c₁ μ s σ q₁ q₂) := by
  have hc : c₁ + μ * c₁ ≠ 0 := by
    rw [show c₁ + μ * c₁ = c₁ * (1 + μ) by ring]
    exact mul_ne_zero hc₁ hμ
  have hy_eq : (1 - σ) / (c₁ + μ * c₁) = (1 - σ) / (c₁ * (1 + μ)) := by
    rw [show c₁ + μ * c₁ = c₁ * (1 + μ) by ring]
  have hd := hasFDerivAt_assumptionA (c₁ := c₁) (c₂ := μ * c₁) (s := s) (σ := σ)
    (q₁ := q₁) (q₂ := q₂) (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) hc hσ hs hq₁ hq₂
  dsimp only at hd
  rw [← assumptionBEq_eq_assumptionAEq hc₁ hμ, hy_eq] at hd
  exact hd

end Duopoly

/-! ### 2. Explicit Quasi-Polynomial Parameters under Assumption B -/

/-- Parameter $\alpha_0$ under Assumption B. -/
noncomputable def regimeAlpha0 (c₁ μ s σ q₁ k₁ k₃ : ℝ) : ℝ :=
  2 * k₁ * c₁ ^ 2 * s * q₁ * k₃ * σ * (μ + 1) / (1 - σ)

lemma regimeAlpha0_def (c₁ μ s σ q₁ k₁ k₃ : ℝ) :
    regimeAlpha0 c₁ μ s σ q₁ k₁ k₃ =
      2 * k₁ * c₁ ^ 2 * s * q₁ * k₃ * σ * (μ + 1) / (1 - σ) := rfl

/-- Parameter $\alpha_1$ under Assumption B. -/
noncomputable def regimeAlpha1 (c₁ μ s σ q₁ k₁ k₃ : ℝ) : ℝ :=
  (-s * k₃ * q₁ * σ ^ 2 * (σ - 2) -
    (k₁ * (q₁ * s - 2 * (μ + 1)) * c₁ ^ 2 + s * q₁ * k₃) * σ -
    2 * c₁ ^ 2 * k₁ * (μ + 1)) / (-1 + σ) ^ 2

lemma regimeAlpha1_def (c₁ μ s σ q₁ k₁ k₃ : ℝ) :
    regimeAlpha1 c₁ μ s σ q₁ k₁ k₃ =
      (-s * k₃ * q₁ * σ ^ 2 * (σ - 2) -
        (k₁ * (q₁ * s - 2 * (μ + 1)) * c₁ ^ 2 + s * q₁ * k₃) * σ -
        2 * c₁ ^ 2 * k₁ * (μ + 1)) / (-1 + σ) ^ 2 := rfl

/-- Parameter $\beta_0$ under Assumption B. -/
noncomputable def regimeBeta0 (c₁ μ s σ q₂ k₂ k₄ : ℝ) : ℝ :=
  2 * k₂ * c₁ ^ 2 * μ * s * q₂ * k₄ * σ * (μ + 1) / (1 - σ)

lemma regimeBeta0_def (c₁ μ s σ q₂ k₂ k₄ : ℝ) :
    regimeBeta0 c₁ μ s σ q₂ k₂ k₄ =
      2 * k₂ * c₁ ^ 2 * μ * s * q₂ * k₄ * σ * (μ + 1) / (1 - σ) := rfl

/-- Parameter $\beta_1$ under Assumption B. -/
noncomputable def regimeBeta1 (c₁ μ s σ q₂ k₂ k₄ : ℝ) : ℝ :=
  ((-k₂ * μ * (μ * q₂ * s - 2 * (μ + 1)) * c₁ ^ 2 - s * q₂ * k₄) * σ -
    2 * c₁ ^ 2 * k₂ * μ * (μ + 1) - s * k₄ * q₂ * σ ^ 2 * (σ - 2)) / (-1 + σ) ^ 2

lemma regimeBeta1_def (c₁ μ s σ q₂ k₂ k₄ : ℝ) :
    regimeBeta1 c₁ μ s σ q₂ k₂ k₄ =
      ((-k₂ * μ * (μ * q₂ * s - 2 * (μ + 1)) * c₁ ^ 2 - s * q₂ * k₄) * σ -
        2 * c₁ ^ 2 * k₂ * μ * (μ + 1) - s * k₄ * q₂ * σ ^ 2 * (σ - 2)) / (-1 + σ) ^ 2 := rfl

/-- Coupling parameter $a$ under Assumption B. -/
noncomputable def regimeA (c₁ μ s σ q₁ k₁ : ℝ) : ℝ :=
  k₁ * ((μ * q₁ * s - μ ^ 2 + 1) * σ + μ ^ 2 - 1) * c₁ ^ 2 / (-1 + σ) ^ 2

lemma regimeA_def (c₁ μ s σ q₁ k₁ : ℝ) :
    regimeA c₁ μ s σ q₁ k₁ =
      k₁ * ((μ * q₁ * s - μ ^ 2 + 1) * σ + μ ^ 2 - 1) * c₁ ^ 2 / (-1 + σ) ^ 2 := rfl

/-- Coupling parameter $b$ under Assumption B. -/
noncomputable def regimeB (c₁ μ s σ q₁ k₁ k₃ : ℝ) : ℝ :=
  k₁ * c₁ ^ 2 * s * q₁ * k₃ * σ * (μ - 1) * (μ + 1) / (-1 + σ)

lemma regimeB_def (c₁ μ s σ q₁ k₁ k₃ : ℝ) :
    regimeB c₁ μ s σ q₁ k₁ k₃ =
      k₁ * c₁ ^ 2 * s * q₁ * k₃ * σ * (μ - 1) * (μ + 1) / (-1 + σ) := rfl

/-- Coupling parameter $c$ under Assumption B. -/
noncomputable def regimeC (c₁ μ s σ q₂ k₂ : ℝ) : ℝ :=
  k₂ * ((μ * q₂ * s + μ ^ 2 - 1) * σ - μ ^ 2 + 1) * c₁ ^ 2 / (-1 + σ) ^ 2

lemma regimeC_def (c₁ μ s σ q₂ k₂ : ℝ) :
    regimeC c₁ μ s σ q₂ k₂ =
      k₂ * ((μ * q₂ * s + μ ^ 2 - 1) * σ - μ ^ 2 + 1) * c₁ ^ 2 / (-1 + σ) ^ 2 := rfl

/-- Coupling parameter $d$ under Assumption B (with the corrected denominator $1 - \sigma$). -/
noncomputable def regimeD (c₁ μ s σ q₂ k₂ k₄ : ℝ) : ℝ :=
  k₂ * c₁ ^ 2 * s * q₂ * k₄ * σ * (μ - 1) * (μ + 1) / (1 - σ)

lemma regimeD_def (c₁ μ s σ q₂ k₂ k₄ : ℝ) :
    regimeD c₁ μ s σ q₂ k₂ k₄ =
      k₂ * c₁ ^ 2 * s * q₂ * k₄ * σ * (μ - 1) * (μ + 1) / (1 - σ) := rfl

private lemma linMatAB_block_params {c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ}
    (hc₁ : c₁ ≠ 0) (hμ : 1 + μ ≠ 0) (hσ : 1 - σ ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    let A := Duopoly.linMatAB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄
    let B := Duopoly.linMatBB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄
    A 0 0 * A 2 2 - A 0 2 * A 2 0 = regimeAlpha0 c₁ μ s σ q₁ k₁ k₃ ∧
    A 0 0 + A 2 2 = regimeAlpha1 c₁ μ s σ q₁ k₁ k₃ ∧
    A 1 1 * A 3 3 - A 1 3 * A 3 1 = regimeBeta0 c₁ μ s σ q₂ k₂ k₄ ∧
    A 1 1 + A 3 3 = regimeBeta1 c₁ μ s σ q₂ k₂ k₄ ∧
    A 0 1 = regimeA c₁ μ s σ q₁ k₁ ∧
    A 0 1 * A 2 2 - A 2 1 * A 0 2 = regimeB c₁ μ s σ q₁ k₁ k₃ ∧
    B 1 0 = regimeC c₁ μ s σ q₂ k₂ ∧
    B 1 0 * A 3 3 - B 3 0 * A 1 3 = regimeD c₁ μ s σ q₂ k₂ k₄ := by
  dsimp only
  simp only [Duopoly.linMatAB_def, Duopoly.linMatBB_def, Duopoly.linMatA_def, Duopoly.linMatB_def,
    Duopoly.assumptionB_def, Duopoly.assumptionA_speed₁, Duopoly.assumptionA_speed₂,
    Duopoly.assumptionA_speed₃, Duopoly.assumptionA_speed₄, Duopoly.assumptionA_auditProb₁,
    Duopoly.assumptionA_auditProb₂, Duopoly.assumptionA_taxRate, Duopoly.assumptionBEq_zero,
    Duopoly.assumptionBEq_one, Matrix.of_apply]
  rw [regimeAlpha0_def, regimeAlpha1_def, regimeBeta0_def, regimeBeta1_def,
    regimeA_def, regimeB_def, regimeC_def, regimeD_def]
  have hσ' : -1 + σ ≠ 0 := by intro h; apply hσ; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · field_simp [hc₁, hμ, hσ, hσ', hq₁, hq₂]
    ring

/-- Characteristic quasi-polynomial of `(linMatAB, linMatBB)` under Assumption B equals
`cournotQuasipoly` with parameters `regimeAlpha0` through `regimeD`. -/
theorem delayCharQuasipoly_assumptionB_eq {c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ}
    (hc₁ : c₁ ≠ 0) (hμ : 1 + μ ≠ 0) (hσ : 1 - σ ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (τ : ℝ) (z : ℂ) :
    delayCharQuasipoly (Duopoly.linMatAB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄)
      (Duopoly.linMatBB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄) τ z =
      cournotQuasipoly (regimeAlpha0 c₁ μ s σ q₁ k₁ k₃) (regimeAlpha1 c₁ μ s σ q₁ k₁ k₃)
        (regimeBeta0 c₁ μ s σ q₂ k₂ k₄) (regimeBeta1 c₁ μ s σ q₂ k₂ k₄)
        (regimeA c₁ μ s σ q₁ k₁) (regimeB c₁ μ s σ q₁ k₁ k₃)
        (regimeC c₁ μ s σ q₂ k₂) (regimeD c₁ μ s σ q₂ k₂ k₄) τ z := by
  obtain ⟨hα₀, hα₁, hβ₀, hβ₁, ha, hb, hc, hd⟩ :=
    linMatAB_block_params (c₁ := c₁) (μ := μ) (s := s) (σ := σ) (q₁ := q₁) (q₂ := q₂)
      (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) hc₁ hμ hσ hq₁ hq₂
  have hblock := Duopoly.delayCharQuasipoly_block_eq
    (A := Duopoly.linMatAB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄)
    (B := Duopoly.linMatBB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄) ?_ ?_ ?_ ?_ ?_ ?_ ?_ τ z
  · dsimp only at hblock
    rw [hα₀, hα₁, hβ₀, hβ₁, hb, hd, ha, hc] at hblock
    exact hblock
  · simp [Duopoly.linMatAB_def, Duopoly.linMatA_def]
  · simp [Duopoly.linMatAB_def, Duopoly.linMatA_def]
  · simp [Duopoly.linMatAB_def, Duopoly.linMatA_def]
  · simp [Duopoly.linMatAB_def, Duopoly.linMatA_def]
  · simp [Duopoly.linMatAB_def, Duopoly.linMatA_def]
  · simp [Duopoly.linMatAB_def, Duopoly.linMatA_def]
  · intro i j h1 h2
    simp only [Duopoly.linMatBB_def, Duopoly.linMatB_def, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp_all

/-- Exact formula for $a_{12} = a^2 c^2$ under Assumption B matching Section 3.1. -/
theorem cournotPoly_assumptionB_coeff_twelve (c₁ μ s σ q₁ q₂ k₁ k₂ : ℝ) :
    regimeA c₁ μ s σ q₁ k₁ ^ 2 * regimeC c₁ μ s σ q₂ k₂ ^ 2 =
      k₁ ^ 2 * c₁ ^ 8 * (-μ * q₁ * s * σ + μ ^ 2 * σ - μ ^ 2 - σ + 1) ^ 2 *
        k₂ ^ 2 * (μ * q₂ * s * σ + μ ^ 2 * σ - μ ^ 2 - σ + 1) ^ 2 / (-1 + σ) ^ 8 := by
  rw [regimeA_def, regimeC_def]
  by_cases hσ : -1 + σ = 0
  · simp [hσ]
  · field_simp [hσ]
    ring

/-- Exact formula for $a_0 = \alpha_0^2 \beta_0^2 b^2 d^2 - b^4 d^4$ under Assumption B matching
Section 3.1. -/
theorem cournotPoly_assumptionB_coeff_zero (c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ) :
    regimeAlpha0 c₁ μ s σ q₁ k₁ k₃ ^ 2 * regimeBeta0 c₁ μ s σ q₂ k₂ k₄ ^ 2 *
        regimeB c₁ μ s σ q₁ k₁ k₃ ^ 2 * regimeD c₁ μ s σ q₂ k₂ k₄ ^ 2 -
        regimeB c₁ μ s σ q₁ k₁ k₃ ^ 4 * regimeD c₁ μ s σ q₂ k₂ k₄ ^ 4 =
      -(k₁ ^ 4 * c₁ ^ 16 * s ^ 8 * q₁ ^ 4 * k₃ ^ 4 * σ ^ 8 * (μ - 1) ^ 4 * (μ + 1) ^ 10 *
          k₂ ^ 4 * q₂ ^ 4 * k₄ ^ 4 * (μ ^ 2 - 6 * μ + 1)) / (-1 + σ) ^ 8 := by
  rw [regimeAlpha0_def, regimeBeta0_def, regimeB_def, regimeD_def]
  by_cases hσ : 1 - σ = 0
  · have hσ' : -1 + σ = 0 := by linarith
    simp only [hσ, hσ', div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_self]
  · have hσ' : -1 + σ ≠ 0 := by intro h; apply hσ; linarith
    field_simp [hσ, hσ']
    ring

/-! ### 3. Unconditional Zero-Delay Hurwitz Stability -/

private lemma regimeParams_in_uv {c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ} (hσ : 1 - σ ≠ 0) :
    let u₁ := k₁ * c₁ ^ 2 / (1 - σ)
    let u₂ := k₂ * c₁ ^ 2 / (1 - σ)
    let v₁ := k₃ * q₁ * s * σ
    let v₂ := k₄ * q₂ * s * σ
    let w₁ := q₁ * s * σ / (1 - σ)
    let w₂ := q₂ * s * σ / (1 - σ)
    regimeAlpha0 c₁ μ s σ q₁ k₁ k₃ = 2 * (μ + 1) * u₁ * v₁ ∧
    regimeAlpha1 c₁ μ s σ q₁ k₁ k₃ = -((2 * (μ + 1) + w₁) * u₁ + v₁) ∧
    regimeBeta0 c₁ μ s σ q₂ k₂ k₄ = 2 * μ * (μ + 1) * u₂ * v₂ ∧
    regimeBeta1 c₁ μ s σ q₂ k₂ k₄ = -((2 * μ * (μ + 1) + μ ^ 2 * w₂) * u₂ + v₂) ∧
    regimeA c₁ μ s σ q₁ k₁ = (μ ^ 2 - 1 + μ * w₁) * u₁ ∧
    regimeB c₁ μ s σ q₁ k₁ k₃ = -(μ ^ 2 - 1) * u₁ * v₁ ∧
    regimeC c₁ μ s σ q₂ k₂ = (1 - μ ^ 2 + μ * w₂) * u₂ ∧
    regimeD c₁ μ s σ q₂ k₂ k₄ = (μ ^ 2 - 1) * u₂ * v₂ := by
  dsimp only
  rw [regimeAlpha0_def, regimeAlpha1_def, regimeBeta0_def, regimeBeta1_def,
    regimeA_def, regimeB_def, regimeC_def, regimeD_def]
  have hσ' : -1 + σ ≠ 0 := by intro h; apply hσ; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hσ, hσ']
  · field_simp [hσ, hσ']; ring
  · field_simp [hσ, hσ']
  · field_simp [hσ, hσ']; ring
  · field_simp [hσ, hσ']; ring
  · field_simp [hσ, hσ']; ring
  · field_simp [hσ, hσ']; ring
  · field_simp [hσ, hσ']; ring

private lemma reducedPoly_at_zero_formula {c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ} (hσ : 1 - σ ≠ 0) :
    let u₁ := k₁ * c₁ ^ 2 / (1 - σ)
    let u₂ := k₂ * c₁ ^ 2 / (1 - σ)
    let v₁ := k₃ * q₁ * s * σ
    let v₂ := k₄ * q₂ * s * σ
    cournotReducedPoly (regimeAlpha0 c₁ μ s σ q₁ k₁ k₃) (regimeAlpha1 c₁ μ s σ q₁ k₁ k₃)
      (regimeBeta0 c₁ μ s σ q₂ k₂ k₄) (regimeBeta1 c₁ μ s σ q₂ k₂ k₄)
      (regimeA c₁ μ s σ q₁ k₁) (regimeB c₁ μ s σ q₁ k₁ k₃)
      (regimeC c₁ μ s σ q₂ k₂) (regimeD c₁ μ s σ q₂ k₂ k₄) 0 =
      u₁ ^ 2 * u₂ ^ 2 * v₁ ^ 2 * v₂ ^ 2 * (μ + 1) ^ 6 * (-μ ^ 2 + 6 * μ - 1) := by
  obtain ⟨hα₀, _, hβ₀, _, _, hb, _, hd⟩ :=
    regimeParams_in_uv (c₁ := c₁) (μ := μ) (s := s) (σ := σ) (q₁ := q₁) (q₂ := q₂)
      (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) hσ
  dsimp only at hα₀ hβ₀ hb hd ⊢
  rw [cournotReducedPoly_def, hα₀, hβ₀, hb, hd]
  ring

/-- If $\sigma \ge 0$ and $(A + B)$ is Hurwitz stable under Assumption B, then $\sigma > 0$. -/
theorem sigma_pos_of_isHurwitzStable_assumptionB {c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ}
    (hc₁ : c₁ ≠ 0) (hμ : 1 + μ ≠ 0) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (h0 : (Duopoly.linMatAB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ +
      Duopoly.linMatBB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄).IsHurwitzStable) :
    0 < σ := by
  refine lt_of_le_of_ne hσ0 fun hσ_eq ↦ ?_
  have hq : delayCharQuasipoly (Duopoly.linMatAB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄)
      (Duopoly.linMatBB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄) 0 0 = 0 := by
    rw [delayCharQuasipoly_assumptionB_eq hc₁ hμ (sub_ne_zero.mpr hσ1.ne') hq₁ hq₂,
      cournotQuasipoly_zero, ← hσ_eq, regimeAlpha0_def, regimeB_def]
    simp
  have hst := (isDelayAsympStable_zero_iff _ _).mpr h0 0 hq
  simp at hst

/-- **Unconditional zero-delay Hurwitz stability**: under Assumption B with positive parameters
$(c_1, \mu, s, q_1, q_2, k_1, k_2, k_3, k_4)$ and $\sigma \in (0, 1)$, the zero-delay matrix
$A + B$ is Hurwitz stable. -/
theorem isHurwitzStable_assumptionB_zero_delay {c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ}
    (hc₁ : 0 < c₁) (hμ : 0 < μ) (hs : 0 < s) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) :
    (Duopoly.linMatAB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ +
      Duopoly.linMatBB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄).IsHurwitzStable := by
  let A := Duopoly.linMatAB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄
  let B := Duopoly.linMatBB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄
  let α₀ := regimeAlpha0 c₁ μ s σ q₁ k₁ k₃
  let α₁ := regimeAlpha1 c₁ μ s σ q₁ k₁ k₃
  let β₀ := regimeBeta0 c₁ μ s σ q₂ k₂ k₄
  let β₁ := regimeBeta1 c₁ μ s σ q₂ k₂ k₄
  let a := regimeA c₁ μ s σ q₁ k₁
  let b := regimeB c₁ μ s σ q₁ k₁ k₃
  let c := regimeC c₁ μ s σ q₂ k₂
  let d := regimeD c₁ μ s σ q₂ k₂ k₄
  have hσ_sub : 1 - σ ≠ 0 := sub_ne_zero.mpr hσ1.ne'
  have hμ_ne : 1 + μ ≠ 0 := by linarith
  have hq : ∀ z : ℂ, aeval z (A + B).charpoly = cournotQuasipoly α₀ α₁ β₀ β₁ a b c d 0 z := by
    intro z
    have h1 : delayCharQuasipoly A B 0 z = aeval z (A + B).charpoly := by
      rw [delayCharQuasipoly_zero_delay]
      norm_num
    rw [← h1]
    exact delayCharQuasipoly_assumptionB_eq hc₁.ne' hμ_ne hσ_sub hq₁.ne' hq₂.ne' 0 z
  let u₁ := k₁ * c₁ ^ 2 / (1 - σ)
  let u₂ := k₂ * c₁ ^ 2 / (1 - σ)
  let v₁ := k₃ * q₁ * s * σ
  let v₂ := k₄ * q₂ * s * σ
  let w₁ := q₁ * s * σ / (1 - σ)
  let w₂ := q₂ * s * σ / (1 - σ)
  have hu₁ : 0 < u₁ := div_pos (mul_pos hk₁ (sq_pos_of_pos hc₁)) (sub_pos.mpr hσ1)
  have hu₂ : 0 < u₂ := div_pos (mul_pos hk₂ (sq_pos_of_pos hc₁)) (sub_pos.mpr hσ1)
  have hv₁ : 0 < v₁ := by positivity
  have hv₂ : 0 < v₂ := by positivity
  have hw₁ : 0 < w₁ := div_pos (by positivity) (sub_pos.mpr hσ1)
  have hw₂ : 0 < w₂ := div_pos (by positivity) (sub_pos.mpr hσ1)
  let C₀ := (μ + 1) ^ 2
  let P₁ := 2 * (μ + 1) + w₁
  let P₂ := 2 * μ * (μ + 1) + μ ^ 2 * w₂
  let Q₁ := 2 * (μ + 1)
  let Q₂ := 2 * μ * (μ + 1)
  let M₁ := C₀ + μ * w₁
  let M₂ := C₀ + μ * w₂
  let M₁₂ := C₀ + μ * (w₁ + w₂)
  have hC₀ : 0 < C₀ := sq_pos_of_pos (by linarith)
  have hP₁ : 0 < P₁ := by dsimp [P₁]; positivity
  have hP₂ : 0 < P₂ := by dsimp [P₂]; positivity
  let a₃ := P₁ * u₁ + P₂ * u₂ + v₁ + v₂
  let a₂ := C₀ * M₁₂ * u₁ * u₂ + P₁ * u₁ * v₂ + P₂ * u₂ * v₁ + v₁ * v₂ +
    Q₁ * u₁ * v₁ + Q₂ * u₂ * v₂
  let a₁ := C₀ * M₂ * u₁ * u₂ * v₁ + C₀ * M₁ * u₁ * u₂ * v₂ + (Q₁ * u₁ + Q₂ * u₂) * v₁ * v₂
  let a₀ := C₀ ^ 2 * u₁ * u₂ * v₁ * v₂
  obtain ⟨hα₀, hα₁, hβ₀, hβ₁, ha, hb, hc, hd⟩ :=
    regimeParams_in_uv (c₁ := c₁) (μ := μ) (s := s) (σ := σ) (q₁ := q₁) (q₂ := q₂)
      (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) hσ_sub
  have hpoly : ∀ z : ℂ, cournotQuasipoly α₀ α₁ β₀ β₁ a b c d 0 z =
      z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) := by
    intro z
    rw [cournotQuasipoly_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    have ha₃_eq : a₃ = -(α₁ + β₁) := by
      dsimp [a₃, P₁, P₂, α₁, β₁]; rw [hα₁, hβ₁]; ring
    have ha₂_eq : a₂ = α₁ * β₁ + α₀ + β₀ - a * c := by
      dsimp [a₂, C₀, M₁₂, P₁, P₂, Q₁, Q₂, α₀, α₁, β₀, β₁, a, c]
      rw [hα₀, hα₁, hβ₀, hβ₁, ha, hc]; ring
    have ha₁_eq : a₁ = -(α₀ * β₁ + α₁ * β₀) + (a * d + b * c) := by
      dsimp [a₁, C₀, M₁, M₂, Q₁, Q₂, α₀, α₁, β₀, β₁, a, b, c, d]
      rw [hα₀, hα₁, hβ₀, hβ₁, ha, hb, hc, hd]; ring
    have ha₀_eq : a₀ = α₀ * β₀ - b * d := by
      dsimp [a₀, C₀, α₀, β₀, b, d]; rw [hα₀, hβ₀, hb, hd]; ring
    rw [ha₃_eq, ha₂_eq, ha₁_eq, ha₀_eq]
    push_cast
    ring
  rw [isHurwitzStable_iff]
  intro z hz
  have hz' : z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 := by
    rw [← hpoly z, ← hq z]
    exact hz
  have ha₃_pos : 0 < a₃ := by dsimp [a₃]; positivity
  have ha₁_pos : 0 < a₁ := by dsimp [a₁, M₁, M₂, Q₁, Q₂]; positivity
  have ha₀_pos : 0 < a₀ := by dsimp [a₀]; positivity
  have hH₂_ge : a₃ * (P₁ * u₁ * v₂ + P₂ * u₂ * v₁ + v₁ * v₂) ≤ a₃ * a₂ - a₁ := by
    have hid : a₃ * a₂ - a₁ - a₃ * (P₁ * u₁ * v₂ + P₂ * u₂ * v₁ + v₁ * v₂) =
        (P₁ * u₁ + P₂ * u₂) * (C₀ * M₁₂ * u₁ * u₂ + Q₁ * u₁ * v₁ + Q₂ * u₂ * v₂) +
          Q₁ * u₁ * v₁ ^ 2 + Q₂ * u₂ * v₂ ^ 2 +
          C₀ * μ * w₁ * u₁ * u₂ * v₁ + C₀ * μ * w₂ * u₁ * u₂ * v₂ := by
      dsimp [a₃, a₂, a₁, M₁, M₂, M₁₂]
      ring
    have hpos : 0 ≤ a₃ * a₂ - a₁ - a₃ * (P₁ * u₁ * v₂ + P₂ * u₂ * v₁ + v₁ * v₂) := by
      rw [hid]; dsimp [Q₁, Q₂, M₁₂]; positivity
    linarith
  have ha₁_ge : C₀ ^ 2 * u₁ * u₂ * (v₁ + v₂) ≤ a₁ := by
    have hid : a₁ - C₀ ^ 2 * u₁ * u₂ * (v₁ + v₂) =
        C₀ * μ * w₂ * u₁ * u₂ * v₁ + C₀ * μ * w₁ * u₁ * u₂ * v₂ +
          (Q₁ * u₁ + Q₂ * u₂) * v₁ * v₂ := by
      dsimp [a₁, M₁, M₂]; ring
    have hpos : 0 ≤ a₁ - C₀ ^ 2 * u₁ * u₂ * (v₁ + v₂) := by
      rw [hid]; dsimp [Q₁, Q₂]; positivity
    linarith
  have hprod_le : a₃ * (P₁ * u₁ * v₂ + P₂ * u₂ * v₁ + v₁ * v₂) * (C₀ ^ 2 * u₁ * u₂ * (v₁ + v₂)) ≤
      (a₃ * a₂ - a₁) * a₁ :=
    mul_le_mul hH₂_ge ha₁_ge (by positivity) (le_trans (by positivity) hH₂_ge)
  have hgap : 0 < a₃ * (P₁ * u₁ * v₂ + P₂ * u₂ * v₁ + v₁ * v₂) * (C₀ ^ 2 * u₁ * u₂ * (v₁ + v₂)) -
      a₀ * a₃ ^ 2 := by
    have hid : a₃ * (P₁ * u₁ * v₂ + P₂ * u₂ * v₁ + v₁ * v₂) * (C₀ ^ 2 * u₁ * u₂ * (v₁ + v₂)) -
        a₀ * a₃ ^ 2 =
        C₀ ^ 2 * u₁ * u₂ * a₃ * (P₁ * u₁ * v₂ ^ 2 + P₂ * u₂ * v₁ ^ 2) := by
      dsimp [a₀, a₃]; ring
    rw [hid]
    positivity
  have hH₃ : a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁ := by linarith
  exact (Polynomial.forall_re_neg_of_quartic_iff_minimal a₃ a₂ a₁ a₀).mpr
    ⟨ha₃_pos, ha₁_pos, ha₀_pos, hH₃⟩ z hz'

/-! ### 4. Regime 1: Delay-Dependent Stability ($\mu \notin [3 - 2\sqrt{2}, 3 + 2\sqrt{2}]$) -/

/-- General delay-instability root existence: if `α₀ * β₀ ≠ 0` and `|α₀ * β₀| < |b * d|`, then
`cournotQuasipoly` admits a root `z` with `0 < z.re` at some delay `τ > 0`. -/
theorem exists_delay_root_re_pos_of_norm_mul_gt_at_zero {α₀ α₁ β₀ β₁ a b c d : ℝ}
    (hR0 : α₀ * β₀ ≠ 0) (hgt : |α₀ * β₀| < |b * d|) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ z : ℂ, 0 < z.re ∧ cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ z = 0 := by
  let R : ℂ → ℂ := fun z ↦ (z ^ 2 - (α₁ : ℂ) * z + (α₀ : ℂ)) * (z ^ 2 - (β₁ : ℂ) * z + (β₀ : ℂ))
  let S : ℂ → ℂ := fun z ↦ ((a : ℂ) * z - (b : ℂ)) * ((c : ℂ) * z - (d : ℂ))
  let f : ℂ → ℂ := fun z ↦ S z / R z
  have hR_cont : Continuous R := by
    dsimp [R]
    fun_prop
  have hS_cont : Continuous S := by
    dsimp [S]
    fun_prop
  have hR_zero : R 0 = ((α₀ * β₀ : ℝ) : ℂ) := by
    dsimp [R]; push_cast; ring
  have hS_zero : S 0 = ((b * d : ℝ) : ℂ) := by
    dsimp [S]; push_cast; ring
  have hR0_ne : R 0 ≠ 0 := by
    rw [hR_zero, ne_eq, Complex.ofReal_eq_zero]
    exact hR0
  have hf_cont0 : ContinuousAt f 0 :=
    hS_cont.continuousAt.div hR_cont.continuousAt hR0_ne
  have hf0_norm : 1 < ‖f 0‖ := by
    dsimp [f]
    rw [norm_div, hR_zero, hS_zero, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, one_lt_div (abs_pos.mpr hR0)]
    exact hgt
  let r : ℝ := (1 + ‖f 0‖) / 2
  have hr_gt : 1 < r := by dsimp [r]; linarith
  have hr_lt : r < ‖f 0‖ := by dsimp [r]; linarith
  have hR_ev0 : ∀ᶠ z in 𝓝 (0 : ℂ), R z ≠ 0 :=
    hR_cont.continuousAt.eventually_ne hR0_ne
  have hf_ev0 : ∀ᶠ z in 𝓝 (0 : ℂ), r < ‖f z‖ :=
    (continuous_norm.continuousAt.comp hf_cont0).eventually (lt_mem_nhds hr_lt)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp (hR_ev0.and hf_ev0)
  let ω₁ : ℝ := δ₀ / 2
  have hω₁_pos : 0 < ω₁ := half_pos hδ₀_pos
  let z₁ : ℂ := Complex.I * (ω₁ : ℂ)
  have hz₁_dist : dist z₁ 0 < δ₀ := by
    rw [dist_zero_right, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hω₁_pos]
    exact half_lt_self hδ₀_pos
  obtain ⟨hR₁_ne, hnorm₁_gt⟩ := hδ₀ hz₁_dist
  let w₁ : ℂ := f z₁
  have hw₁_pos : 0 < ‖w₁‖ := lt_trans (lt_trans zero_lt_one hr_gt) hnorm₁_gt
  have hw₁_ne : w₁ ≠ 0 := norm_ne_zero_iff.mp hw₁_pos.ne'
  let g : ℝ → ℂ := fun σ ↦ f ((σ : ℂ) + z₁)
  have hf_cont₁ : ContinuousAt f z₁ :=
    hS_cont.continuousAt.div hR_cont.continuousAt hR₁_ne
  have hσ_map : Continuous (fun σ : ℝ ↦ (σ : ℂ) + z₁) :=
    Complex.continuous_ofReal.add continuous_const
  have hg_cont : ContinuousAt g 0 := by
    change ContinuousAt (fun σ : ℝ ↦ f ((σ : ℂ) + z₁)) (0 : ℝ)
    refine ContinuousAt.comp (g := f) (f := fun σ : ℝ ↦ (σ : ℂ) + z₁) ?_
      (hσ_map.continuousAt (x := (0 : ℝ)))
    simpa only [Complex.ofReal_zero, zero_add] using hf_cont₁
  have hg0 : g 0 = w₁ := by simp [g, w₁]
  have hR_ev₁ : ∀ᶠ σ : ℝ in 𝓝 (0 : ℝ), R ((σ : ℂ) + z₁) ≠ 0 := by
    have hR_comp : ContinuousAt (fun σ : ℝ ↦ R ((σ : ℂ) + z₁)) (0 : ℝ) :=
      ContinuousAt.comp (g := R) (f := fun σ : ℝ ↦ (σ : ℂ) + z₁)
        (by simpa only [Complex.ofReal_zero, zero_add] using hR_cont.continuousAt (x := z₁))
        (hσ_map.continuousAt (x := (0 : ℝ)))
    exact hR_comp.eventually_ne (by simpa only [Complex.ofReal_zero, zero_add] using hR₁_ne)
  have hg_norm_ev : ∀ᶠ σ : ℝ in 𝓝 (0 : ℝ), r < ‖g σ‖ := by
    have hgn : ContinuousAt (fun σ : ℝ ↦ ‖g σ‖) (0 : ℝ) :=
      continuous_norm.continuousAt.comp hg_cont
    exact hgn.eventually (lt_mem_nhds (by dsimp only; rw [hg0]; exact hnorm₁_gt))
  have hg_div_ev : ∀ᶠ σ : ℝ in 𝓝 (0 : ℝ), ‖g σ / w₁ - 1‖ < 1 / 2 := by
    have hcont_div : ContinuousAt (fun σ : ℝ ↦ ‖g σ / w₁ - 1‖) (0 : ℝ) :=
      continuous_norm.continuousAt.comp ((hg_cont.div_const w₁).sub continuousAt_const)
    have h0 : ‖g 0 / w₁ - 1‖ < 1 / 2 := by
      rw [hg0, div_self hw₁_ne, sub_self, norm_zero]
      norm_num
    exact hcont_div.eventually (gt_mem_nhds (by dsimp only; exact h0))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hR_ev₁.and (hg_norm_ev.and hg_div_ev))
  let δ₁ : ℝ := δ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hδ_pos
  have hball : ∀ σ ∈ Icc 0 δ₁, dist σ 0 < δ := fun σ hσ ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hσ.1]
    exact lt_of_le_of_lt hσ.2 (half_lt_self hδ_pos)
  have hg_re_pos : ∀ σ ∈ Icc 0 δ₁, 0 < (g σ / w₁).re := fun σ hσ ↦ by
    have hnorm := (hδ (hball σ hσ)).2.2
    have hre : |(g σ / w₁ - 1).re| < 1 / 2 :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) hnorm
    rw [Complex.sub_re, Complex.one_re] at hre
    linarith [(abs_lt.mp hre).1]
  let n : ℕ := Nat.succ ⌈(ω₁ * (Real.log ‖g δ₁‖ / δ₁) - w₁.arg + Real.pi / 2) /
    (2 * Real.pi)⌉₊
  let ψ : ℝ → ℝ := fun σ ↦ w₁.arg + 2 * Real.pi * (n : ℝ) + (g σ / w₁).arg
  let h : ℝ → ℝ := fun σ ↦ ω₁ * Real.log ‖g σ‖ - σ * ψ σ
  have hg_contOn : ContinuousOn g (Icc 0 δ₁) :=
    (hS_cont.comp hσ_map).continuousOn.div (hR_cont.comp hσ_map).continuousOn
      fun σ hσ ↦ (hδ (hball σ hσ)).1
  have hlog_contOn : ContinuousOn (fun σ ↦ Real.log ‖g σ‖) (Icc 0 δ₁) :=
    hg_contOn.norm.log fun σ hσ ↦
      (lt_trans (lt_trans zero_lt_one hr_gt) (hδ (hball σ hσ)).2.1).ne'
  have hψ_contOn : ContinuousOn ψ (Icc 0 δ₁) := by
    have hdiv_contOn : ContinuousOn (fun t ↦ g t / w₁) (Icc 0 δ₁) := hg_contOn.div_const w₁
    refine continuousOn_const.add fun σ hσ ↦ ?_
    have hslit : g σ / w₁ ∈ Complex.slitPlane := Or.inl (hg_re_pos σ hσ)
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun t ↦ g t / w₁)
      (Complex.continuousAt_arg hslit) (hdiv_contOn σ hσ)
  have hh_contOn : ContinuousOn h (Icc 0 δ₁) :=
    (continuousOn_const.mul hlog_contOn).sub (continuousOn_id.mul hψ_contOn)
  have hh0_pos : 0 < h 0 := by
    dsimp [h]
    rw [zero_mul, sub_zero, hg0]
    exact mul_pos hω₁_pos (Real.log_pos (lt_trans hr_gt hnorm₁_gt))
  have hψ_gt : ω₁ * (Real.log ‖g δ₁‖ / δ₁) < ψ δ₁ := by
    have harg_abs : |(g δ₁ / w₁).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hg_re_pos δ₁ ⟨hδ₁_pos.le, le_rfl⟩))
    have harg_ge : -(Real.pi / 2) < (g δ₁ / w₁).arg := (abs_lt.mp harg_abs).1
    have hn_gt : (ω₁ * (Real.log ‖g δ₁‖ / δ₁) - w₁.arg + Real.pi / 2) / (2 * Real.pi) <
        (n : ℝ) := by
      refine lt_of_le_of_lt (Nat.le_ceil _) ?_
      exact_mod_cast Nat.lt_succ_self _
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hmul : ω₁ * (Real.log ‖g δ₁‖ / δ₁) - w₁.arg + Real.pi / 2 < 2 * Real.pi * (n : ℝ) :=
      ((div_lt_iff₀ h2pi).mp hn_gt).trans_eq (mul_comm _ _)
    dsimp [ψ]
    linarith
  have hhδ_neg : h δ₁ < 0 := by
    have hmul : ω₁ * Real.log ‖g δ₁‖ < δ₁ * ψ δ₁ := by
      have := mul_lt_mul_of_pos_left hψ_gt hδ₁_pos
      calc ω₁ * Real.log ‖g δ₁‖ = δ₁ * (ω₁ * (Real.log ‖g δ₁‖ / δ₁)) := by
            field_simp [hδ₁_pos.ne']
        _ < δ₁ * ψ δ₁ := this
    dsimp [h]
    linarith
  obtain ⟨σ₀, hσ₀_mem, hσ₀_root⟩ :=
    intermediate_value_Icc' hδ₁_pos.le hh_contOn ⟨hhδ_neg.le, hh0_pos.le⟩
  have hσ₀_pos : 0 < σ₀ := by
    refine lt_of_le_of_ne hσ₀_mem.1 fun h0 ↦ ?_
    rw [← h0] at hσ₀_root
    exact lt_irrefl 0 (hh0_pos.trans_eq hσ₀_root)
  have hψ_pos : 0 < ψ σ₀ := by
    have hlog_pos : 0 < Real.log ‖g σ₀‖ :=
      Real.log_pos (lt_trans hr_gt (hδ (hball σ₀ hσ₀_mem)).2.1)
    have hmul_pos : 0 < σ₀ * ψ σ₀ := by
      have : ω₁ * Real.log ‖g σ₀‖ = σ₀ * ψ σ₀ := sub_eq_zero.mp hσ₀_root
      rw [← this]
      exact mul_pos hω₁_pos hlog_pos
    exact pos_of_mul_pos_right hmul_pos hσ₀_pos.le
  let τ₀ : ℝ := ψ σ₀ / ω₁
  have hτ₀_pos : 0 < τ₀ := div_pos hψ_pos hω₁_pos
  let z₀ : ℂ := (σ₀ : ℂ) + z₁
  have hz₀_re : 0 < z₀.re := by simp [z₀, z₁, hσ₀_pos]
  have hωτ : ω₁ * τ₀ = ψ σ₀ := mul_div_cancel₀ _ hω₁_pos.ne'
  have hστ : σ₀ * τ₀ = Real.log ‖g σ₀‖ := by
    have heq : σ₀ * ψ σ₀ = ω₁ * Real.log ‖g σ₀‖ := (sub_eq_zero.mp hσ₀_root).symm
    calc σ₀ * τ₀ = σ₀ * (ψ σ₀ / ω₁) := rfl
      _ = (σ₀ * ψ σ₀) / ω₁ := mul_div_assoc' _ _ _
      _ = (ω₁ * Real.log ‖g σ₀‖) / ω₁ := by rw [heq]
      _ = Real.log ‖g σ₀‖ := mul_div_cancel_left₀ _ hω₁_pos.ne'
  have hgσ₀_ne : g σ₀ ≠ 0 :=
    norm_ne_zero_iff.mp (lt_trans (lt_trans zero_lt_one hr_gt) (hδ (hball σ₀ hσ₀_mem)).2.1).ne'
  have hdiv_ne : g σ₀ / w₁ ≠ 0 := div_ne_zero hgσ₀_ne hw₁_ne
  have hexp_eq : Complex.exp (z₀ * (τ₀ : ℂ)) = g σ₀ := by
    have hsplit : z₀ * (τ₀ : ℂ) = ((σ₀ * τ₀ : ℝ) : ℂ) + ((ω₁ * τ₀ : ℝ) : ℂ) * Complex.I := by
      dsimp [z₀, z₁]; push_cast; ring
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, hστ,
      Real.exp_log (norm_pos_iff.mpr hgσ₀_ne), hωτ]
    have harg_split : ((ψ σ₀ : ℝ) : ℂ) * Complex.I =
        ((w₁.arg : ℝ) : ℂ) * Complex.I +
          (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I +
            (((g σ₀ / w₁).arg : ℝ) : ℂ) * Complex.I) := by
      dsimp [ψ]; push_cast; ring
    rw [harg_split, Complex.exp_add, Complex.exp_add]
    have h2pin : Complex.exp (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
      have heq : ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I =
          (n : ℕ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [heq, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have hw₁_polar : Complex.exp (((w₁.arg : ℝ) : ℂ) * Complex.I) = w₁ / (‖w₁‖ : ℂ) := by
      conv_rhs => arg 1; rw [← Complex.norm_mul_exp_arg_mul_I w₁]
      rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hw₁_pos.ne')]
    have hq_polar : Complex.exp ((((g σ₀ / w₁).arg : ℝ) : ℂ) * Complex.I) =
        (g σ₀ / w₁) / (‖g σ₀ / w₁‖ : ℂ) := by
      conv_rhs => arg 1; rw [← Complex.norm_mul_exp_arg_mul_I (g σ₀ / w₁)]
      rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hdiv_ne).ne')]
    rw [h2pin, one_mul, hw₁_polar, hq_polar]
    have hnorm_prod : (‖w₁‖ : ℂ) * (‖g σ₀ / w₁‖ : ℂ) = (‖g σ₀‖ : ℂ) := by
      rw [← Complex.ofReal_mul, ← norm_mul, mul_div_cancel₀ _ hw₁_ne]
    calc (‖g σ₀‖ : ℂ) * ((w₁ / (‖w₁‖ : ℂ)) * ((g σ₀ / w₁) / (‖g σ₀ / w₁‖ : ℂ)))
        = (‖g σ₀‖ : ℂ) * ((w₁ * (g σ₀ / w₁)) / ((‖w₁‖ : ℂ) * (‖g σ₀ / w₁‖ : ℂ))) := by ring
      _ = (‖g σ₀‖ : ℂ) * (g σ₀ / (‖g σ₀‖ : ℂ)) := by
          rw [mul_div_cancel₀ _ hw₁_ne, hnorm_prod]
      _ = g σ₀ := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hgσ₀_ne).ne')
  have hR_ne : R z₀ ≠ 0 := (hδ (hball σ₀ hσ₀_mem)).1
  have hS_eq : S z₀ = Complex.exp (z₀ * (τ₀ : ℂ)) * R z₀ := by
    rw [hexp_eq]
    exact (div_mul_cancel₀ (S z₀) hR_ne).symm
  have hq_zero : cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ₀ z₀ = 0 := by
    change R z₀ - Complex.exp (-z₀ * (τ₀ : ℂ)) * ((a : ℂ) * z₀ - (b : ℂ)) *
        ((c : ℂ) * z₀ - (d : ℂ)) = 0
    have hexp_neg : Complex.exp (-z₀ * (τ₀ : ℂ)) * Complex.exp (z₀ * (τ₀ : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    calc R z₀ - Complex.exp (-z₀ * (τ₀ : ℂ)) * ((a : ℂ) * z₀ - (b : ℂ)) *
          ((c : ℂ) * z₀ - (d : ℂ))
        = R z₀ - Complex.exp (-z₀ * (τ₀ : ℂ)) * S z₀ := by dsimp [S]; ring
      _ = R z₀ - (Complex.exp (-z₀ * (τ₀ : ℂ)) * Complex.exp (z₀ * (τ₀ : ℂ))) * R z₀ := by
          rw [hS_eq]; ring
      _ = 0 := by rw [hexp_neg]; ring
  exact ⟨τ₀, hτ₀_pos, z₀, hz₀_re, hq_zero⟩

private lemma quadratic_mu_bounds {μ : ℝ} :
    (μ ∈ Ioo 0 (3 - 2 * Real.sqrt 2) ∪ Ioi (3 + 2 * Real.sqrt 2) ↔
      0 < μ ∧ 0 < μ ^ 2 - 6 * μ + 1) ∧
    (μ ∈ Icc (3 - 2 * Real.sqrt 2) (3 + 2 * Real.sqrt 2) ↔ 0 ≤ -μ ^ 2 + 6 * μ - 1) := by
  have hfac : (μ - (3 - 2 * Real.sqrt 2)) * (μ - (3 + 2 * Real.sqrt 2)) =
      μ ^ 2 - 6 * μ + 1 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination -4 * hsq
  have hlo_pos : 0 < 3 - 2 * Real.sqrt 2 := by
    have hlt : 2 * Real.sqrt 2 < 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith
  have hord : 3 - 2 * Real.sqrt 2 < 3 + 2 * Real.sqrt 2 := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  constructor
  · constructor
    · rintro (⟨h0, h1⟩ | h2)
      · exact ⟨h0, hfac ▸ mul_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr (h1.trans hord))⟩
      · exact ⟨hlo_pos.trans (hord.trans h2),
          hfac ▸ mul_pos (sub_pos.mpr (hord.trans h2)) (sub_pos.mpr h2)⟩
    · rintro ⟨h0, hpoly⟩
      have hmul : 0 < (μ - (3 - 2 * Real.sqrt 2)) * (μ - (3 + 2 * Real.sqrt 2)) := hfac ▸ hpoly
      rcases mul_pos_iff.mp hmul with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inr (sub_pos.mp hb)
      · exact Or.inl ⟨h0, sub_neg.mp ha⟩
  · constructor
    · rintro ⟨h1, h2⟩
      have hmul : (μ - (3 - 2 * Real.sqrt 2)) * (μ - (3 + 2 * Real.sqrt 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr h2)
      linarith [hfac, hmul]
    · intro hnonneg
      have hmul : (μ - (3 - 2 * Real.sqrt 2)) * (μ - (3 + 2 * Real.sqrt 2)) ≤ 0 := by
        linarith [hfac, hnonneg]
      rcases mul_nonpos_iff.mp hmul with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨sub_nonneg.mp ha, sub_nonpos.mp hb⟩
      · exfalso
        have hlt1 : μ ≤ 3 - 2 * Real.sqrt 2 := sub_nonpos.mp ha
        have hlt2 : 3 + 2 * Real.sqrt 2 ≤ μ := sub_nonneg.mp hb
        linarith

private lemma cournotQ_assumptionB_pos {c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ ω : ℝ}
    (hc₁ : 0 < c₁) (hμ : 0 < μ) (hs : 0 < s) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) (hω : ω ≠ 0) :
    0 < cournotQ (regimeA c₁ μ s σ q₁ k₁) (regimeB c₁ μ s σ q₁ k₁ k₃)
      (regimeC c₁ μ s σ q₂ k₂) (regimeD c₁ μ s σ q₂ k₂ k₄) ω := by
  have hσ_sub : 1 - σ ≠ 0 := sub_ne_zero.mpr hσ1.ne'
  obtain ⟨_, _, _, _, ha, hb, hc, hd⟩ :=
    regimeParams_in_uv (c₁ := c₁) (μ := μ) (s := s) (σ := σ) (q₁ := q₁) (q₂ := q₂)
      (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) hσ_sub
  rw [cournotQ_def]
  rcases eq_or_ne μ 1 with rfl | hμ1
  · have ha_pos : 0 < regimeA c₁ 1 s σ q₁ k₁ := by
      rw [ha]
      simp only [one_pow, sub_self, one_mul, zero_add]
      exact mul_pos (div_pos (by positivity) (sub_pos.mpr hσ1))
        (div_pos (mul_pos hk₁ (sq_pos_of_pos hc₁)) (sub_pos.mpr hσ1))
    have hc_pos : 0 < regimeC c₁ 1 s σ q₂ k₂ := by
      rw [hc]
      simp only [one_pow, sub_self, one_mul, zero_add]
      exact mul_pos (div_pos (by positivity) (sub_pos.mpr hσ1))
        (div_pos (mul_pos hk₂ (sq_pos_of_pos hc₁)) (sub_pos.mpr hσ1))
    have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
    positivity
  · have hb_ne : regimeB c₁ μ s σ q₁ k₁ k₃ ≠ 0 := by
      rw [hb]
      have hm : μ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hμ1 (by nlinarith))
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hm)
        (div_pos (mul_pos hk₁ (sq_pos_of_pos hc₁)) (sub_pos.mpr hσ1)).ne')
        (by positivity : 0 < k₃ * q₁ * s * σ).ne'
    have hd_ne : regimeD c₁ μ s σ q₂ k₂ k₄ ≠ 0 := by
      rw [hd]
      have hm : μ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hμ1 (by nlinarith))
      exact mul_ne_zero (mul_ne_zero hm
        (div_pos (mul_pos hk₂ (sq_pos_of_pos hc₁)) (sub_pos.mpr hσ1)).ne')
        (by positivity : 0 < k₄ * q₂ * s * σ).ne'
    have hb2 : 0 < regimeB c₁ μ s σ q₁ k₁ k₃ ^ 2 := sq_pos_of_ne_zero hb_ne
    have hd2 : 0 < regimeD c₁ μ s σ q₂ k₂ k₄ ^ 2 := sq_pos_of_ne_zero hd_ne
    positivity

private lemma exists_pos_root_cournotReducedPoly_of_neg_at_zero
    {α₀ α₁ β₀ β₁ a b c d : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hG0 : cournotReducedPoly α₀ α₁ β₀ β₁ a b c d 0 < 0) :
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ cournotReducedPoly α₀ α₁ β₀ β₁ a b c d (ω₀ ^ 2) = 0 := by
  let G : ℝ → ℝ := cournotReducedPoly α₀ α₁ β₀ β₁ a b c d
  obtain ⟨R₀, hR₀_ge, hα_le, hβ_le, hcd_lt⟩ :
      ∃ R₀ : ℝ, 1 ≤ R₀ ∧ 2 * α₀ ≤ R₀ ∧ 2 * β₀ ≤ R₀ ∧
        16 * ((c ^ 2 + d ^ 2) * (a ^ 2 + b ^ 2)) < R₀ := by
    refine ⟨1 + 2 * α₀ + 2 * β₀ + 16 * ((c ^ 2 + d ^ 2) * (a ^ 2 + b ^ 2)), ?_, ?_, ?_, ?_⟩
    · linarith [hα₀, hβ₀,
        mul_nonneg (add_nonneg (sq_nonneg c) (sq_nonneg d))
          (add_nonneg (sq_nonneg a) (sq_nonneg b))]
    · linarith [hβ₀,
        mul_nonneg (add_nonneg (sq_nonneg c) (sq_nonneg d))
          (add_nonneg (sq_nonneg a) (sq_nonneg b))]
    · linarith [hα₀,
        mul_nonneg (add_nonneg (sq_nonneg c) (sq_nonneg d))
          (add_nonneg (sq_nonneg a) (sq_nonneg b))]
    · linarith [hα₀, hβ₀]
  have hR₀_pos : 0 < R₀ := by linarith
  have hG_R₀ : 0 < G R₀ := by
    have h1 : R₀ / 2 ≤ R₀ - α₀ := by linarith
    have h2 : R₀ / 2 ≤ R₀ - β₀ := by linarith
    have hprod_lb : R₀ ^ 4 / 16 ≤ (R₀ - α₀) ^ 2 * (R₀ - β₀) ^ 2 := by
      have hsq1 : (R₀ / 2) ^ 2 ≤ (R₀ - α₀) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have hsq2 : (R₀ / 2) ^ 2 ≤ (R₀ - β₀) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      calc R₀ ^ 4 / 16 = (R₀ / 2) ^ 2 * (R₀ / 2) ^ 2 := by ring
        _ ≤ (R₀ - α₀) ^ 2 * (R₀ - β₀) ^ 2 := mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
    have hpow_lb : (R₀ - α₀) ^ 2 * (R₀ - β₀) ^ 2 ≤
        ((R₀ - α₀) ^ 2 + α₁ ^ 2 * R₀) * ((R₀ - β₀) ^ 2 + β₁ ^ 2 * R₀) :=
      mul_le_mul (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
    have hrhs_ub : (c ^ 2 * R₀ + d ^ 2) * (a ^ 2 * R₀ + b ^ 2) < R₀ ^ 4 / 16 := by
      have hd_le : d ^ 2 ≤ d ^ 2 * R₀ := le_mul_of_one_le_right (sq_nonneg d) hR₀_ge
      have hb_le : b ^ 2 ≤ b ^ 2 * R₀ := le_mul_of_one_le_right (sq_nonneg b) hR₀_ge
      have hc_le : c ^ 2 * R₀ + d ^ 2 ≤ (c ^ 2 + d ^ 2) * R₀ := by linarith
      have ha_le : a ^ 2 * R₀ + b ^ 2 ≤ (a ^ 2 + b ^ 2) * R₀ := by linarith
      have hR23 : R₀ ^ 3 ≤ R₀ ^ 4 := by
        calc R₀ ^ 3 = R₀ ^ 3 * 1 := by ring
          _ ≤ R₀ ^ 3 * R₀ := mul_le_mul_of_nonneg_left hR₀_ge (by positivity)
          _ = R₀ ^ 4 := by ring
      calc (c ^ 2 * R₀ + d ^ 2) * (a ^ 2 * R₀ + b ^ 2)
          ≤ ((c ^ 2 + d ^ 2) * R₀) * ((a ^ 2 + b ^ 2) * R₀) :=
            mul_le_mul hc_le ha_le (by positivity) (by positivity)
        _ = (16 * ((c ^ 2 + d ^ 2) * (a ^ 2 + b ^ 2))) * R₀ ^ 2 / 16 := by ring
        _ < R₀ * R₀ ^ 2 / 16 :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hcd_lt (sq_pos_of_pos hR₀_pos))
              (by norm_num)
        _ = R₀ ^ 3 / 16 := by ring
        _ ≤ R₀ ^ 4 / 16 := div_le_div_of_nonneg_right hR23 (by norm_num)
    have hG_eq : G R₀ = ((R₀ - α₀) ^ 2 + α₁ ^ 2 * R₀) * ((R₀ - β₀) ^ 2 + β₁ ^ 2 * R₀) -
        (c ^ 2 * R₀ + d ^ 2) * (a ^ 2 * R₀ + b ^ 2) := by
      simp only [G, cournotReducedPoly_def]
    linarith
  have hG_cont : Continuous G := by
    change Continuous fun u ↦ cournotReducedPoly α₀ α₁ β₀ β₁ a b c d u
    simp only [cournotReducedPoly_def]
    fun_prop
  obtain ⟨u₀, hu₀_mem, hu₀_root⟩ :=
    intermediate_value_Icc hR₀_pos.le hG_cont.continuousOn ⟨hG0.le, hG_R₀.le⟩
  have hu₀_pos : 0 < u₀ := by
    refine lt_of_le_of_ne hu₀_mem.1 fun h0_eq ↦ ?_
    rw [← h0_eq] at hu₀_root
    dsimp [G] at hu₀_root
    linarith
  exact ⟨Real.sqrt u₀, Real.sqrt_pos.mpr hu₀_pos, by rw [Real.sq_sqrt hu₀_pos.le]; exact hu₀_root⟩

/-- **Delay-dependent stability regime (`Corollary_DelayDep`, Part 1)**: under Assumption B with
$\mu \in (0, 3 - 2\sqrt{2}) \cup (3 + 2\sqrt{2}, \infty)$ and zero-delay Hurwitz stability, the
delayed linear system `(linMatAB, linMatBB)` is delay-dependent stable, admits a positive
frequency root $\omega_0 > 0$ of $P(\omega_0) = 0$ with $Q(\omega_0) > 0$, and admits a critical
delay $\tau_0 \in (0, 2\pi/\omega_0)$ solving $q(i\omega_0, \tau_0) = 0$. -/
theorem isDelayDepStable_of_assumptionB_regime1 {c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ}
    (hc₁ : 0 < c₁) (hμ : μ ∈ Ioo 0 (3 - 2 * Real.sqrt 2) ∪ Ioi (3 + 2 * Real.sqrt 2))
    (hs : 0 < s) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (h0 : (Duopoly.linMatAB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄ +
      Duopoly.linMatBB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄).IsHurwitzStable) :
    IsDelayDepStable (Duopoly.linMatAB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄)
      (Duopoly.linMatBB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄) ∧
    ∃ ω₀ : ℝ, 0 < ω₀ ∧
      cournotPoly (regimeAlpha0 c₁ μ s σ q₁ k₁ k₃) (regimeAlpha1 c₁ μ s σ q₁ k₁ k₃)
        (regimeBeta0 c₁ μ s σ q₂ k₂ k₄) (regimeBeta1 c₁ μ s σ q₂ k₂ k₄)
        (regimeA c₁ μ s σ q₁ k₁) (regimeB c₁ μ s σ q₁ k₁ k₃)
        (regimeC c₁ μ s σ q₂ k₂) (regimeD c₁ μ s σ q₂ k₂ k₄) ω₀ = 0 ∧
      0 < cournotQ (regimeA c₁ μ s σ q₁ k₁) (regimeB c₁ μ s σ q₁ k₁ k₃)
        (regimeC c₁ μ s σ q₂ k₂) (regimeD c₁ μ s σ q₂ k₂ k₄) ω₀ ∧
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 2 * Real.pi / ω₀ ∧
        delayCharQuasipoly (Duopoly.linMatAB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄)
          (Duopoly.linMatBB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄) τ₀ (Complex.I * (ω₀ : ℂ)) = 0 := by
  obtain ⟨hμ_pos, hμ_quad⟩ := quadratic_mu_bounds.1.mp hμ
  have hμ_ne : 1 + μ ≠ 0 := by linarith
  have hσ_pos : 0 < σ :=
    sigma_pos_of_isHurwitzStable_assumptionB hc₁.ne' hμ_ne hσ0 hσ1 hq₁.ne' hq₂.ne' h0
  have hσ_sub : 1 - σ ≠ 0 := sub_ne_zero.mpr hσ1.ne'
  obtain ⟨hα₀, _, hβ₀, _, _, hb, _, hd⟩ :=
    regimeParams_in_uv (c₁ := c₁) (μ := μ) (s := s) (σ := σ) (q₁ := q₁) (q₂ := q₂)
      (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₄) hσ_sub
  have hu₁ : 0 < k₁ * c₁ ^ 2 / (1 - σ) :=
    div_pos (mul_pos hk₁ (sq_pos_of_pos hc₁)) (sub_pos.mpr hσ1)
  have hu₂ : 0 < k₂ * c₁ ^ 2 / (1 - σ) :=
    div_pos (mul_pos hk₂ (sq_pos_of_pos hc₁)) (sub_pos.mpr hσ1)
  have hv₁ : 0 < k₃ * q₁ * s * σ := by positivity
  have hv₂ : 0 < k₄ * q₂ * s * σ := by positivity
  have hα₀_pos : 0 < regimeAlpha0 c₁ μ s σ q₁ k₁ k₃ := by rw [hα₀]; positivity
  have hβ₀_pos : 0 < regimeBeta0 c₁ μ s σ q₂ k₂ k₄ := by rw [hβ₀]; positivity
  have hR0_ne : regimeAlpha0 c₁ μ s σ q₁ k₁ k₃ * regimeBeta0 c₁ μ s σ q₂ k₂ k₄ ≠ 0 :=
    (mul_pos hα₀_pos hβ₀_pos).ne'
  have hred0_neg : cournotReducedPoly (regimeAlpha0 c₁ μ s σ q₁ k₁ k₃)
      (regimeAlpha1 c₁ μ s σ q₁ k₁ k₃) (regimeBeta0 c₁ μ s σ q₂ k₂ k₄)
      (regimeBeta1 c₁ μ s σ q₂ k₂ k₄) (regimeA c₁ μ s σ q₁ k₁)
      (regimeB c₁ μ s σ q₁ k₁ k₃) (regimeC c₁ μ s σ q₂ k₂)
      (regimeD c₁ μ s σ q₂ k₂ k₄) 0 < 0 := by
    rw [reducedPoly_at_zero_formula hσ_sub]
    have hfac : -μ ^ 2 + 6 * μ - 1 < 0 := by linarith
    exact mul_neg_of_pos_of_neg (by positivity) hfac
  have hgt_abs : |regimeAlpha0 c₁ μ s σ q₁ k₁ k₃ * regimeBeta0 c₁ μ s σ q₂ k₂ k₄| <
      |regimeB c₁ μ s σ q₁ k₁ k₃ * regimeD c₁ μ s σ q₂ k₂ k₄| := by
    rw [cournotReducedPoly_def] at hred0_neg
    simp only [zero_sub, mul_zero, add_zero, neg_sq, zero_add] at hred0_neg
    have hsq : (regimeAlpha0 c₁ μ s σ q₁ k₁ k₃ * regimeBeta0 c₁ μ s σ q₂ k₂ k₄) ^ 2 <
        (regimeB c₁ μ s σ q₁ k₁ k₃ * regimeD c₁ μ s σ q₂ k₂ k₄) ^ 2 := by
      linarith
    exact sq_lt_sq.mp hsq
  obtain ⟨τ₁, hτ₁_pos, z₁, hz₁_re, hq₁_zero⟩ :=
    exists_delay_root_re_pos_of_norm_mul_gt_at_zero hR0_ne hgt_abs
  have hdep : IsDelayDepStable (Duopoly.linMatAB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄)
      (Duopoly.linMatBB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄) := by
    refine ⟨(isDelayAsympStable_zero_iff _ _).mpr h0, τ₁, hτ₁_pos, fun hst ↦ ?_⟩
    have hz1' : delayCharQuasipoly (Duopoly.linMatAB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄)
        (Duopoly.linMatBB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄) τ₁ z₁ = 0 := by
      rw [delayCharQuasipoly_assumptionB_eq hc₁.ne' hμ_ne hσ_sub hq₁.ne' hq₂.ne']
      exact hq₁_zero
    exact absurd (hst z₁ hz1') (not_lt.mpr hz₁_re.le)
  obtain ⟨ω₀, hω₀_pos, hred_root⟩ :=
    exists_pos_root_cournotReducedPoly_of_neg_at_zero hα₀_pos hβ₀_pos hred0_neg
  have hP_zero : cournotPoly (regimeAlpha0 c₁ μ s σ q₁ k₁ k₃) (regimeAlpha1 c₁ μ s σ q₁ k₁ k₃)
      (regimeBeta0 c₁ μ s σ q₂ k₂ k₄) (regimeBeta1 c₁ μ s σ q₂ k₂ k₄)
      (regimeA c₁ μ s σ q₁ k₁) (regimeB c₁ μ s σ q₁ k₁ k₃)
      (regimeC c₁ μ s σ q₂ k₂) (regimeD c₁ μ s σ q₂ k₂ k₄) ω₀ = 0 := by
    rw [cournotPoly_eq_Q_mul_reduced, hred_root, mul_zero]
  have hQ_pos : 0 < cournotQ (regimeA c₁ μ s σ q₁ k₁) (regimeB c₁ μ s σ q₁ k₁ k₃)
      (regimeC c₁ μ s σ q₂ k₂) (regimeD c₁ μ s σ q₂ k₂ k₄) ω₀ :=
    cournotQ_assumptionB_pos hc₁ hμ_pos hs hσ_pos hσ1 hq₁ hq₂ hk₁ hk₂ hk₃ hk₄ hω₀_pos.ne'
  have hq0_ne : cournotQuasipoly (regimeAlpha0 c₁ μ s σ q₁ k₁ k₃) (regimeAlpha1 c₁ μ s σ q₁ k₁ k₃)
      (regimeBeta0 c₁ μ s σ q₂ k₂ k₄) (regimeBeta1 c₁ μ s σ q₂ k₂ k₄)
      (regimeA c₁ μ s σ q₁ k₁) (regimeB c₁ μ s σ q₁ k₁ k₃)
      (regimeC c₁ μ s σ q₂ k₂) (regimeD c₁ μ s σ q₂ k₂ k₄) 0 (Complex.I * (ω₀ : ℂ)) ≠ 0 := by
    intro hz
    have hzero : delayCharQuasipoly (Duopoly.linMatAB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄)
        (Duopoly.linMatBB c₁ μ s σ q₁ q₂ k₁ k₂ k₃ k₄) 0 (Complex.I * (ω₀ : ℂ)) = 0 := by
      rw [delayCharQuasipoly_assumptionB_eq hc₁.ne' hμ_ne hσ_sub hq₁.ne' hq₂.ne']
      exact hz
    have hre := ((isDelayAsympStable_zero_iff _ _).mpr h0) (Complex.I * (ω₀ : ℂ)) hzero
    simp at hre
  obtain ⟨τ₀, hτ₀_pos, hτ₀_lt, _, _, hq_τ₀⟩ :=
    exists_delay_of_cournotPoly_eq_zero hω₀_pos hP_zero hQ_pos.ne' hq0_ne
  refine ⟨hdep, ω₀, hω₀_pos, hP_zero, hQ_pos, τ₀, hτ₀_pos, hτ₀_lt, ?_⟩
  rw [delayCharQuasipoly_assumptionB_eq hc₁.ne' hμ_ne hσ_sub hq₁.ne' hq₂.ne']
  exact hq_τ₀

/-! ### 5. Regime 2: Repaired Symmetric Delay-Independent Stability -/

/-- Delay-independent stability regime under equal audit probabilities ($q_1 = q_2$) and equal
declared-revenue adjustment speeds ($k_3 = k_4$): for arbitrary positive output speeds
$k_1, k_2 > 0$, $\mu \in [3 - 2\sqrt{2}, 3 + 2\sqrt{2}]$, and Hurwitz stability at $\tau = 0$, the
reduced frequency polynomial is strictly positive at every $\omega \ne 0$ and the system
`(linMatAB, linMatBB)` is delay-independent stable. -/
theorem isDelayIndepStable_of_assumptionB_regime2_symm {c₁ μ s σ q₁ k₁ k₂ k₃ : ℝ}
    (hc₁ : 0 < c₁) (hμ : μ ∈ Icc (3 - 2 * Real.sqrt 2) (3 + 2 * Real.sqrt 2))
    (hs : 0 < s) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hq₁ : 0 < q₁)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    (h0 : (Duopoly.linMatAB c₁ μ s σ q₁ q₁ k₁ k₂ k₃ k₃ +
      Duopoly.linMatBB c₁ μ s σ q₁ q₁ k₁ k₂ k₃ k₃).IsHurwitzStable) :
    IsDelayIndepStable (Duopoly.linMatAB c₁ μ s σ q₁ q₁ k₁ k₂ k₃ k₃)
      (Duopoly.linMatBB c₁ μ s σ q₁ q₁ k₁ k₂ k₃ k₃) ∧
    ∀ ω : ℝ, ω ≠ 0 →
      0 < cournotReducedPoly (regimeAlpha0 c₁ μ s σ q₁ k₁ k₃)
        (regimeAlpha1 c₁ μ s σ q₁ k₁ k₃) (regimeBeta0 c₁ μ s σ q₁ k₂ k₃)
        (regimeBeta1 c₁ μ s σ q₁ k₂ k₃) (regimeA c₁ μ s σ q₁ k₁)
        (regimeB c₁ μ s σ q₁ k₁ k₃) (regimeC c₁ μ s σ q₁ k₂)
        (regimeD c₁ μ s σ q₁ k₂ k₃) (ω ^ 2) := by
  have hμ_quad : 0 ≤ -μ ^ 2 + 6 * μ - 1 := quadratic_mu_bounds.2.mp hμ
  have hμ_pos : 0 < μ := by
    have hlo : 0 < 3 - 2 * Real.sqrt 2 := by
      have : 2 * Real.sqrt 2 < 3 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      linarith
    exact hlo.trans_le hμ.1
  have hμ_ne : 1 + μ ≠ 0 := by linarith
  have hσ_pos : 0 < σ :=
    sigma_pos_of_isHurwitzStable_assumptionB hc₁.ne' hμ_ne hσ0 hσ1 hq₁.ne' hq₁.ne' h0
  have hσ_sub : 1 - σ ≠ 0 := sub_ne_zero.mpr hσ1.ne'
  obtain ⟨hα₀, hα₁, hβ₀, hβ₁, ha, hb, hc, hd⟩ :=
    regimeParams_in_uv (c₁ := c₁) (μ := μ) (s := s) (σ := σ) (q₁ := q₁) (q₂ := q₁)
      (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (k₄ := k₃) hσ_sub
  let u₁ := k₁ * c₁ ^ 2 / (1 - σ)
  let u₂ := k₂ * c₁ ^ 2 / (1 - σ)
  let v := k₃ * q₁ * s * σ
  let w₀ := q₁ * s * σ / (1 - σ)
  have hu₁ : 0 < u₁ := div_pos (mul_pos hk₁ (sq_pos_of_pos hc₁)) (sub_pos.mpr hσ1)
  have hu₂ : 0 < u₂ := div_pos (mul_pos hk₂ (sq_pos_of_pos hc₁)) (sub_pos.mpr hσ1)
  have hv : 0 < v := by positivity
  have hw₀ : 0 < w₀ := div_pos (by positivity) (sub_pos.mpr hσ1)
  have hred_pos : ∀ ω : ℝ, ω ≠ 0 →
      0 < cournotReducedPoly (regimeAlpha0 c₁ μ s σ q₁ k₁ k₃)
        (regimeAlpha1 c₁ μ s σ q₁ k₁ k₃) (regimeBeta0 c₁ μ s σ q₁ k₂ k₃)
        (regimeBeta1 c₁ μ s σ q₁ k₂ k₃) (regimeA c₁ μ s σ q₁ k₁)
        (regimeB c₁ μ s σ q₁ k₁ k₃) (regimeC c₁ μ s σ q₁ k₂)
        (regimeD c₁ μ s σ q₁ k₂ k₃) (ω ^ 2) := by
    intro ω hω
    let W := ω ^ 2
    have hW : 0 < W := sq_pos_of_ne_zero hω
    let S₁ : ℝ :=
      u₂ ^ 2 * v ^ 4 * W * (4 * μ ^ 2 + 8 * μ ^ 3 + 4 * μ ^ 4) +
      u₁ * u₂ ^ 2 * v ^ 3 * w₀ * W * (8 * μ ^ 2 + 16 * μ ^ 3 + 8 * μ ^ 4) +
      u₁ ^ 2 * v ^ 4 * W * (4 + 8 * μ + 4 * μ ^ 2) +
      u₁ ^ 2 * u₂ * v ^ 3 * w₀ * W * (8 * μ ^ 2 + 16 * μ ^ 3 + 8 * μ ^ 4) +
      u₁ ^ 2 * u₂ ^ 2 * v ^ 2 * w₀ * W *
        (16 * μ ^ 2 + 64 * μ ^ 3 + 96 * μ ^ 4 + 64 * μ ^ 5 + 16 * μ ^ 6) +
      u₁ ^ 2 * u₂ ^ 2 * v ^ 2 * w₀ ^ 2 * W *
        (2 * μ ^ 2 + 8 * μ ^ 3 + 12 * μ ^ 4 + 8 * μ ^ 5 + 2 * μ ^ 6) +
      v ^ 4 * W ^ 2 +
      u₂ * v ^ 3 * w₀ * W ^ 2 * 2 * μ ^ 2 +
      u₂ ^ 2 * v ^ 2 * W ^ 2 * (8 * μ ^ 2 + 16 * μ ^ 3 + 8 * μ ^ 4) +
      u₂ ^ 2 * v ^ 2 * w₀ * W ^ 2 * (4 * μ ^ 3 + 4 * μ ^ 4) +
      u₂ ^ 2 * v ^ 2 * w₀ ^ 2 * W ^ 2 * μ ^ 4 +
      u₁ * v ^ 3 * w₀ * W ^ 2 * 2 +
      u₁ * u₂ * v ^ 2 * w₀ ^ 2 * W ^ 2 * 4 * μ ^ 2 +
      u₁ * u₂ ^ 2 * v * w₀ * W ^ 2 * (8 * μ ^ 2 + 16 * μ ^ 3 + 8 * μ ^ 4) +
      u₁ * u₂ ^ 2 * v * w₀ ^ 2 * W ^ 2 * (8 * μ ^ 3 + 8 * μ ^ 4) +
      u₁ * u₂ ^ 2 * v * w₀ ^ 3 * W ^ 2 * 2 * μ ^ 4 +
      u₁ ^ 2 * v ^ 2 * W ^ 2 * (8 + 16 * μ + 8 * μ ^ 2) +
      u₁ ^ 2 * v ^ 2 * w₀ * W ^ 2 * (4 + 4 * μ)
    let S₂ : ℝ :=
      u₁ ^ 2 * v ^ 2 * w₀ ^ 2 * W ^ 2 +
      u₁ ^ 2 * u₂ * v * w₀ * W ^ 2 * (8 * μ ^ 2 + 16 * μ ^ 3 + 8 * μ ^ 4) +
      u₁ ^ 2 * u₂ * v * w₀ ^ 2 * W ^ 2 * (8 * μ ^ 2 + 8 * μ ^ 3) +
      u₁ ^ 2 * u₂ * v * w₀ ^ 3 * W ^ 2 * 2 * μ ^ 2 +
      u₁ ^ 2 * u₂ ^ 2 * w₀ * W ^ 2 *
        (16 * μ ^ 2 + 64 * μ ^ 3 + 96 * μ ^ 4 + 64 * μ ^ 5 + 16 * μ ^ 6) +
      u₁ ^ 2 * u₂ ^ 2 * w₀ ^ 2 * W ^ 2 *
        (6 * μ ^ 2 + 24 * μ ^ 3 + 36 * μ ^ 4 + 24 * μ ^ 5 + 6 * μ ^ 6) +
      u₁ ^ 2 * u₂ ^ 2 * w₀ ^ 3 * W ^ 2 * (4 * μ ^ 3 + 8 * μ ^ 4 + 4 * μ ^ 5) +
      v ^ 2 * W ^ 3 * 2 +
      u₂ * v * w₀ * W ^ 3 * 2 * μ ^ 2 +
      u₂ ^ 2 * W ^ 3 * (4 * μ ^ 2 + 8 * μ ^ 3 + 4 * μ ^ 4) +
      u₂ ^ 2 * w₀ * W ^ 3 * (4 * μ ^ 3 + 4 * μ ^ 4) +
      u₂ ^ 2 * w₀ ^ 2 * W ^ 3 * μ ^ 4 +
      u₁ * v * w₀ * W ^ 3 * 2 +
      u₁ ^ 2 * W ^ 3 * (4 + 8 * μ + 4 * μ ^ 2) +
      u₁ ^ 2 * w₀ * W ^ 3 * (4 + 4 * μ) +
      u₁ ^ 2 * w₀ ^ 2 * W ^ 3 +
      W ^ 4
    have hid :
        cournotReducedPoly (regimeAlpha0 c₁ μ s σ q₁ k₁ k₃)
            (regimeAlpha1 c₁ μ s σ q₁ k₁ k₃) (regimeBeta0 c₁ μ s σ q₁ k₂ k₃)
            (regimeBeta1 c₁ μ s σ q₁ k₂ k₃) (regimeA c₁ μ s σ q₁ k₁)
            (regimeB c₁ μ s σ q₁ k₁ k₃) (regimeC c₁ μ s σ q₁ k₂)
            (regimeD c₁ μ s σ q₁ k₂ k₃) W -
          u₁ ^ 2 * u₂ ^ 2 * (v ^ 2 + W) ^ 2 * (μ + 1) ^ 6 * (-μ ^ 2 + 6 * μ - 1) =
        S₁ + S₂ := by
      rw [cournotReducedPoly_def, hα₀, hα₁, hβ₀, hβ₁, ha, hb, hc, hd]
      change (((W - 2 * (μ + 1) * u₁ * v) ^ 2 + (-((2 * (μ + 1) + w₀) * u₁ + v)) ^ 2 * W) *
          ((W - 2 * μ * (μ + 1) * u₂ * v) ^ 2 +
            (-((2 * μ * (μ + 1) + μ ^ 2 * w₀) * u₂ + v)) ^ 2 * W) -
          (((1 - μ ^ 2 + μ * w₀) * u₂) ^ 2 * W + ((μ ^ 2 - 1) * u₂ * v) ^ 2) *
            (((μ ^ 2 - 1 + μ * w₀) * u₁) ^ 2 * W + (-(μ ^ 2 - 1) * u₁ * v) ^ 2)) -
          u₁ ^ 2 * u₂ ^ 2 * (v ^ 2 + W) ^ 2 * (μ + 1) ^ 6 * (-μ ^ 2 + 6 * μ - 1) = S₁ + S₂
      dsimp [S₁, S₂]
      ring
    have hS₁_pos : 0 < S₁ := by dsimp [S₁]; positivity
    have hS₂_pos : 0 < S₂ := by
      dsimp [S₂]
      have hW4 : 0 < W ^ 4 := pow_pos hW 4
      positivity
    have hconst_nonneg :
        0 ≤ u₁ ^ 2 * u₂ ^ 2 * (v ^ 2 + W) ^ 2 * (μ + 1) ^ 6 * (-μ ^ 2 + 6 * μ - 1) := by
      positivity
    linarith [hid, hS₁_pos, hS₂_pos, hconst_nonneg]
  have hpoly_ne : ∀ ω : ℝ, ω ≠ 0 →
      cournotPoly (regimeAlpha0 c₁ μ s σ q₁ k₁ k₃) (regimeAlpha1 c₁ μ s σ q₁ k₁ k₃)
        (regimeBeta0 c₁ μ s σ q₁ k₂ k₃) (regimeBeta1 c₁ μ s σ q₁ k₂ k₃)
        (regimeA c₁ μ s σ q₁ k₁) (regimeB c₁ μ s σ q₁ k₁ k₃)
        (regimeC c₁ μ s σ q₁ k₂) (regimeD c₁ μ s σ q₁ k₂ k₃) ω ≠ 0 := by
    intro ω hω
    rw [cournotPoly_eq_Q_mul_reduced]
    have hQ_pos := cournotQ_assumptionB_pos hc₁ hμ_pos hs hσ_pos hσ1 hq₁ hq₁ hk₁ hk₂ hk₃ hk₃ hω
    exact (mul_pos hQ_pos (hred_pos ω hω)).ne'
  refine ⟨isDelayIndepStable_of_forall_cournotPoly_ne_zero h0 ?_ hpoly_ne, hred_pos⟩
  exact delayCharQuasipoly_assumptionB_eq hc₁.ne' hμ_ne hσ_sub hq₁.ne' hq₁.ne'

/-! ### 6. Assumption C: Equal Marginal Costs and Equal Parameters ($\mu = 1$) -/

namespace Duopoly

/-- Equilibrium point $(x_1^*, x_2^*, z_1^*, z_2^*)$ under Assumptions B and C
($q_2 = q_1$, $k_2 = k_3 = k_4 = k_1$, $\mu = 1$). -/
noncomputable def assumptionCEq (c₁ s σ q₁ : ℝ) : Fin 4 → ℝ
  | 0 => (1 - σ) / (4 * c₁)
  | 1 => (1 - σ) / (4 * c₁)
  | 2 => 1 / 2 - (1 - q₁) / (q₁ * s)
  | _ => 1 / 2 - (1 - q₁) / (q₁ * s)

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.assumptionCEq`. -/
lemma assumptionCEq_def (c₁ s σ q₁ : ℝ) :
    assumptionCEq c₁ s σ q₁ = fun i ↦ match i with
      | 0 => (1 - σ) / (4 * c₁)
      | 1 => (1 - σ) / (4 * c₁)
      | 2 => 1 / 2 - (1 - q₁) / (q₁ * s)
      | _ => 1 / 2 - (1 - q₁) / (q₁ * s) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
lemma assumptionCEq_zero (c₁ s σ q₁ : ℝ) : assumptionCEq c₁ s σ q₁ 0 = (1 - σ) / (4 * c₁) := rfl

@[simp, grind =]
lemma assumptionCEq_one (c₁ s σ q₁ : ℝ) : assumptionCEq c₁ s σ q₁ 1 = (1 - σ) / (4 * c₁) := rfl

@[simp, grind =]
lemma assumptionCEq_two (c₁ s σ q₁ : ℝ) :
    assumptionCEq c₁ s σ q₁ 2 = 1 / 2 - (1 - q₁) / (q₁ * s) := rfl

@[simp, grind =]
lemma assumptionCEq_three (c₁ s σ q₁ : ℝ) :
    assumptionCEq c₁ s σ q₁ 3 = 1 / 2 - (1 - q₁) / (q₁ * s) := rfl

/-- Identification of `assumptionCEq` with `assumptionBEq` at $\mu = 1, q_2 = q_1$. -/
theorem assumptionCEq_eq_assumptionBEq (c₁ s σ q₁ : ℝ) :
    assumptionCEq c₁ s σ q₁ = assumptionBEq c₁ 1 s σ q₁ q₁ := by
  ext i
  fin_cases i
  · change assumptionCEq c₁ s σ q₁ 0 = assumptionBEq c₁ 1 s σ q₁ q₁ 0
    simp only [assumptionCEq_zero, assumptionBEq_zero]; ring
  · change assumptionCEq c₁ s σ q₁ 1 = assumptionBEq c₁ 1 s σ q₁ q₁ 1
    simp only [assumptionCEq_one, assumptionBEq_one]; ring
  · change assumptionCEq c₁ s σ q₁ 2 = assumptionBEq c₁ 1 s σ q₁ q₁ 2
    simp only [assumptionCEq_two, assumptionBEq_two]; ring
  · change assumptionCEq c₁ s σ q₁ 3 = assumptionBEq c₁ 1 s σ q₁ q₁ 3
    simp only [assumptionCEq_three, assumptionBEq_three]; ring

/-- Existence of the Assumption C equilibrium (`Equilibrium_DelayIndep`). -/
theorem isEquilibrium_assumptionCEq {c₁ s σ q₁ k₁ : ℝ}
    (hc₁ : c₁ ≠ 0) (hσ : 1 - σ ≠ 0) (hs : s ≠ 0) (hq₁ : q₁ ≠ 0) :
    (assumptionB c₁ 1 s σ q₁ q₁ k₁ k₁ k₁ k₁).IsEquilibrium
      (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ s * σ * u) (fun _ ↦ c₁) (fun _ ↦ 1 * c₁)
      (assumptionCEq c₁ s σ q₁) := by
  rw [assumptionCEq_eq_assumptionBEq]
  exact isEquilibrium_assumptionBEq hc₁ (by norm_num) hσ hs hq₁ hq₁

/-- Uniqueness of the Assumption C equilibrium in the positive-output region (`x₁ + x₂ ≠ 0`). -/
theorem eq_assumptionCEq_of_isEquilibrium {c₁ s σ q₁ k₁ : ℝ} {x : Fin 4 → ℝ}
    (hc₁ : c₁ ≠ 0) (hσ0 : σ ≠ 0) (hσ1 : 1 - σ ≠ 0) (hs : s ≠ 0) (hq₁ : q₁ ≠ 0) (hk₁ : k₁ ≠ 0)
    (hy : x 0 + x 1 ≠ 0)
    (heq : (assumptionB c₁ 1 s σ q₁ q₁ k₁ k₁ k₁ k₁).IsEquilibrium
      (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ s * σ * u) (fun _ ↦ c₁) (fun _ ↦ 1 * c₁) x) :
    x = assumptionCEq c₁ s σ q₁ := by
  rw [assumptionCEq_eq_assumptionBEq]
  exact eq_assumptionBEq_of_isEquilibrium hc₁ (by norm_num) hσ0 hσ1 hs hq₁ hq₁ hk₁ hk₁ hk₁ hk₁ hy
    heq

end Duopoly

/-- Explicit twelfth-degree frequency polynomial $P(\omega)$ under Assumptions B and C, with
$a_2 = a_0 = 0$. -/
theorem cournotPoly_assumptionC_eq (c₁ s σ q₁ k₁ ω : ℝ) :
    let a₁₂ := q₁ ^ 4 * s ^ 4 * σ ^ 4 * k₁ ^ 4 * c₁ ^ 8 / (-1 + σ) ^ 8
    let a₁₀ := (2 * q₁ ^ 4 * σ ^ 4 * s ^ 4 * (q₁ * s * σ - 4 * σ + 4) ^ 2 * c₁ ^ 12 /
        (-1 + σ) ^ 12 +
      4 * s ^ 6 * σ ^ 6 * q₁ ^ 6 * c₁ ^ 10 / (-1 + σ) ^ 10 +
      2 * s ^ 6 * σ ^ 6 * q₁ ^ 6 * c₁ ^ 8 / (-1 + σ) ^ 8) * k₁ ^ 6
    let a₈ := ((16 * s ^ 7 * σ ^ 7 * q₁ ^ 7 / (1 - σ) ^ 15 +
        96 * s ^ 6 * σ ^ 6 * q₁ ^ 6 / (-1 + σ) ^ 14 +
        256 * q₁ ^ 5 * s ^ 5 * σ ^ 5 / (1 - σ) ^ 13 +
        256 * q₁ ^ 4 * σ ^ 4 * s ^ 4 / (-1 + σ) ^ 12) * c₁ ^ 16 +
      4 * σ ^ 6 * s ^ 6 * q₁ ^ 6 * (q₁ * s * σ - 4 * σ + 4) ^ 2 / (-1 + σ) ^ 14 * c₁ ^ 14 +
      (6 * s ^ 8 * σ ^ 8 * q₁ ^ 8 / (-1 + σ) ^ 12 +
        16 * s ^ 7 * σ ^ 7 * q₁ ^ 7 / (1 - σ) ^ 11 +
        64 * s ^ 6 * σ ^ 6 * q₁ ^ 6 / (-1 + σ) ^ 10) * c₁ ^ 12 +
      4 * s ^ 8 * σ ^ 8 * q₁ ^ 8 / (-1 + σ) ^ 10 * c₁ ^ 10 +
      s ^ 8 * σ ^ 8 * q₁ ^ 8 / (-1 + σ) ^ 8 * c₁ ^ 8) * k₁ ^ 8
    let a₆ := 32 * q₁ ^ 6 * σ ^ 6 * s ^ 6 * (4 + (q₁ * s - 4) * σ) ^ 2 * k₁ ^ 10 /
        (-1 + σ) ^ 14 * c₁ ^ 16 +
      64 * s ^ 8 * σ ^ 8 * q₁ ^ 8 * k₁ ^ 10 / (-1 + σ) ^ 12 * c₁ ^ 14 +
      32 * s ^ 8 * σ ^ 8 * q₁ ^ 8 * k₁ ^ 10 / (-1 + σ) ^ 10 * c₁ ^ 12
    let a₄ := 256 * q₁ ^ 8 * s ^ 8 * σ ^ 8 * k₁ ^ 12 / (-1 + σ) ^ 12 * c₁ ^ 16
    cournotPoly (regimeAlpha0 c₁ 1 s σ q₁ k₁ k₁) (regimeAlpha1 c₁ 1 s σ q₁ k₁ k₁)
      (regimeBeta0 c₁ 1 s σ q₁ k₁ k₁) (regimeBeta1 c₁ 1 s σ q₁ k₁ k₁)
      (regimeA c₁ 1 s σ q₁ k₁) (regimeB c₁ 1 s σ q₁ k₁ k₁)
      (regimeC c₁ 1 s σ q₁ k₁) (regimeD c₁ 1 s σ q₁ k₁ k₁) ω =
      a₁₂ * ω ^ 12 + a₁₀ * ω ^ 10 + a₈ * ω ^ 8 + a₆ * ω ^ 6 + a₄ * ω ^ 4 := by
  by_cases hσ : 1 - σ = 0
  · have hσ1 : σ = 1 := by linarith
    subst hσ1
    simp [cournotPoly_def, cournotN₁_def, cournotN₂_def, cournotQ_def, cournotPhi_def,
      cournotTheta_def, regimeAlpha0_def, regimeAlpha1_def, regimeBeta0_def, regimeBeta1_def,
      regimeA_def, regimeB_def, regimeC_def, regimeD_def]
  · have hσ' : -1 + σ ≠ 0 := by intro h; apply hσ; linarith
    obtain ⟨hα₀, hα₁, hβ₀, hβ₁, ha, hb, hc, hd⟩ :=
      regimeParams_in_uv (c₁ := c₁) (μ := 1) (s := s) (σ := σ) (q₁ := q₁) (q₂ := q₁)
        (k₁ := k₁) (k₂ := k₁) (k₃ := k₁) (k₄ := k₁) hσ
    dsimp only at hα₀ hα₁ hβ₀ hβ₁ ha hb hc hd ⊢
    rw [cournotPoly_eq_Q_mul_reduced, cournotReducedPoly_def, cournotQ_def,
      hα₀, hα₁, hβ₀, hβ₁, ha, hb, hc, hd]
    field_simp [hσ, hσ']
    ring

/-- Delay-independent stability under Assumptions B and C: for equal marginal costs ($\mu = 1$),
equal audit probabilities ($q_2 = q_1$), and equal speeds ($k_2 = k_3 = k_4 = k_1$), zero-delay
asymptotic stability implies delay-independent stability. -/
theorem isDelayIndepStable_assumptionC {c₁ s σ q₁ k₁ : ℝ}
    (hc₁ : 0 < c₁) (hs : 0 < s) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hq₁ : 0 < q₁) (hk₁ : 0 < k₁)
    (h0 : IsDelayAsympStable (Duopoly.linMatAB c₁ 1 s σ q₁ q₁ k₁ k₁ k₁ k₁)
      (Duopoly.linMatBB c₁ 1 s σ q₁ q₁ k₁ k₁ k₁ k₁) 0) :
    IsDelayIndepStable (Duopoly.linMatAB c₁ 1 s σ q₁ q₁ k₁ k₁ k₁ k₁)
      (Duopoly.linMatBB c₁ 1 s σ q₁ q₁ k₁ k₁ k₁ k₁) := by
  have h0_hurwitz : (Duopoly.linMatAB c₁ 1 s σ q₁ q₁ k₁ k₁ k₁ k₁ +
      Duopoly.linMatBB c₁ 1 s σ q₁ q₁ k₁ k₁ k₁ k₁).IsHurwitzStable :=
    (isDelayAsympStable_zero_iff _ _).mp h0
  have h1_mem : (1 : ℝ) ∈ Icc (3 - 2 * Real.sqrt 2) (3 + 2 * Real.sqrt 2) :=
    quadratic_mu_bounds.2.mpr (by norm_num)
  exact (isDelayIndepStable_of_assumptionB_regime2_symm hc₁ h1_mem hs hσ0 hσ1 hq₁ hk₁ hk₁ hk₁
    h0_hurwitz).1

end Papers.arxiv_2103_02719

end

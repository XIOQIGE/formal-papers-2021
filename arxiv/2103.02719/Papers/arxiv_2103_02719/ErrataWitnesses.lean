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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2103_02719.GeneralStability
public import Papers.arxiv_2103_02719.MarginalCostRegimes
public import Papers.arxiv_2103_02719.Model
public import Papers.arxiv_2103_02719.Simulation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexample Witnesses for Compiled-Source Discrepancies

This module constructs genuine `Papers.«arxiv-2103.02719».Duopoly` witnesses satisfying all
standing assumptions of Itzá-Ortiz, Villafuerte-Segura, and Alvarado-Santos (`arXiv:2103.02719v1`)
that certify each compiled-source mathematical discrepancy documented in
`Papers/arxiv-2103.02719/README.md`:

1. **`Corollary_DelayDep` Part 2 (asymmetric declared-revenue speed and audit counterexamples)**:
   - `Papers.«arxiv-2103.02719».erratum_corollary_delayDep_asymmetric_counterexample` constructs the
     valid Assumption B duopoly `(c₁, μ, s, σ, q₁, q₂, k₁, k₂, k₃, k₄) = (1, 4, 40, 3/4, 1/2,
     1/2, 1, 1, 1, 10)` ($q_1 = q_2$, $k_1 = k_2$, $k_3 \ne k_4$) with
     $\mu = 4 \in [3 - 2\sqrt{2}, 3 + 2\sqrt{2}]$, verifies every derivative, convexity,
     positivity, equilibrium, and zero-delay Hurwitz assumption of Section 2.2 and Section 3.1, and
     proves that the system has a crossing root $\omega_0 \in (6, 7)$ with positive crossing
     velocity, is delay-dependent stable, and admits an unstable root with $\mathrm{Re}(z) > 0$.
   - `Papers.«arxiv-2103.02719».erratum_corollary_delayDep_asymmetric_audit_counterexample`
     constructs the valid Assumption B duopoly `(c₁, μ, s, σ, q₁, q₂, k₁, k₂, k₃, k₄) = (1, 5, 420,
     1/21, 4/5, 1/50, 200/21, 200/21, 5/2, 5/2)` ($k_1 = k_2$, $k_3 = k_4$, $q_1 \ne q_2$) with
     $\mu = 5 \in [3 - 2\sqrt{2}, 3 + 2\sqrt{2}]$, verifies every derivative, convexity,
     positivity, equilibrium, and zero-delay Hurwitz assumption of Section 2.2 and Section 3.1, and
     proves that it likewise admits a crossing root $\omega_0 \in (103, 104)$ and an unstable root
     with $\mathrm{Re}(z) > 0$, certifying that both $k_3 = k_4$ and $q_1 = q_2$ are necessary.
2. **`Corollary_DelayDep` denominator of $d$**:
   `Papers.«arxiv-2103.02719».erratum_parameter_d_sign` checks on the $\mu = 10$ benchmark model
   that the exact determinant $B_{10} A_{33} - B_{30} A_{13} = 11/5$ disagrees in sign with the
   printed denominator $-1 + \sigma$ (`-(11 / 5)`).
3. **`Equilibrium_DelayDep` coordinate $z_2^*$**:
   `Papers.«arxiv-2103.02719».erratum_equilibrium_z2_index` checks on a valid asymmetric-audit
   duopoly ($q_1 = 1/2$, $q_2 = 1/4$) that the printed coordinate using $q_1$ fails `IsEquilibrium`.
4. **Eq. `\eqref{tau0}` and `Corollary_DelayDep` $\tan^{-1}(N_2/N_1)$ branch**:
   `Papers.«arxiv-2103.02719».erratum_arctan_branch_delay` checks on the $\mu = 10$ benchmark model
   that $\omega_0^{-1}\tan^{-1}(N_2/N_1) < 0$ and the $n = 2$ branch
   $\omega_0^{-1}(\tan^{-1}(N_2/N_1) + 2\pi) > 0$ fails $q(i\omega_0, \tau) = 0$.
5. **Eq. `\eqref{tau_particular}` (15) argument inside $p'$**:
   `Papers.«arxiv-2103.02719».erratum_eq15_grad2x_delay_arg` checks that the exact partial
   derivative `grad₂X` of `profit₂` uses $p'(x_{1\tau} + x_2)$ rather than $p'(x_1 + x_2)$
   whenever $x_1 \ne x_{1\tau}$.

## Main declarations

* `Papers.«arxiv-2103.02719».erratum_corollary_delayDep_asymmetric_counterexample`
* `Papers.«arxiv-2103.02719».erratum_corollary_delayDep_asymmetric_audit_counterexample`
* `Papers.«arxiv-2103.02719».erratum_parameter_d_sign`
* `Papers.«arxiv-2103.02719».erratum_equilibrium_z2_index`
* `Papers.«arxiv-2103.02719».erratum_arctan_branch_delay`
* `Papers.«arxiv-2103.02719».erratum_eq15_grad2x_delay_arg`

## Source correspondence

- Source file: `arXivCNSNS.tex`:
  - Theorem `\ref{Corollary_DelayDep}` Part 2 (line 731):
    `Papers.«arxiv-2103.02719».erratum_corollary_delayDep_asymmetric_counterexample`,
    `Papers.«arxiv-2103.02719».erratum_corollary_delayDep_asymmetric_audit_counterexample`.
  - Theorem `\ref{Corollary_DelayDep}` formula for $d$ (line 757):
    `Papers.«arxiv-2103.02719».erratum_parameter_d_sign`.
  - Proposition `\ref{Equilibrium_DelayDep}` formula for $z_2^*$ (line 713):
    `Papers.«arxiv-2103.02719».erratum_equilibrium_z2_index`.
  - Eq. `\eqref{tau0}` (line 545) and Theorem `\ref{Corollary_DelayDep}` (line 728):
    `Papers.«arxiv-2103.02719».erratum_arctan_branch_delay`.
  - Eq. `\eqref{tau_particular}` (line 624):
    `Papers.«arxiv-2103.02719».erratum_eq15_grad2x_delay_arg`.

## Formalization notes

All counterexample and discrepancy witnesses in this module correspond one-to-one with the
formalization notes in `Papers/arxiv-2103.02719/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2103_02719

open Complex Matrix ODE Real Set

private lemma exists_crossing_and_unstable_root_of_reducedPoly_sign_change
    {A B : Matrix (Fin 4) (Fin 4) ℝ} {α₀ α₁ β₀ β₁ a b c d wLo wHi : ℝ}
    (h0 : (A + B).IsHurwitzStable)
    (hq : ∀ τ : ℝ, ∀ z : ℂ,
      delayCharQuasipoly A B τ z = cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ z)
    (hwLo : 0 < wLo) (hw_lt : wLo < wHi)
    (hGlo : cournotReducedPoly α₀ α₁ β₀ β₁ a b c d (wLo ^ 2) < 0)
    (hGhi : 0 < cournotReducedPoly α₀ α₁ β₀ β₁ a b c d (wHi ^ 2))
    (hderiv_on : ∀ u : ℝ, wLo ^ 2 < u → u < wHi ^ 2 →
      0 < deriv (cournotReducedPoly α₀ α₁ β₀ β₁ a b c d) u)
    (hQ_on : ∀ ω : ℝ, 0 < ω → 0 < cournotQ a b c d ω) :
    (∃ ω₀ ∈ Ioo wLo wHi, ∃ τ₀ ∈ Ioo 0 (2 * Real.pi / ω₀),
      delayCharQuasipoly A B τ₀ (Complex.I * (ω₀ : ℂ)) = 0 ∧
      ∃ τ > 0, ∃ z : ℂ, 0 < z.re ∧ delayCharQuasipoly A B τ z = 0) ∧
    IsDelayDepStable A B ∧
    ¬ IsDelayIndepStable A B := by
  let G : ℝ → ℝ := cournotReducedPoly α₀ α₁ β₀ β₁ a b c d
  have hu_lt : wLo ^ 2 < wHi ^ 2 := pow_lt_pow_left₀ hw_lt hwLo.le two_ne_zero
  have hG_cont : Continuous G := by
    change Continuous fun u ↦ cournotReducedPoly α₀ α₁ β₀ β₁ a b c d u
    simp only [cournotReducedPoly_def]
    fun_prop
  obtain ⟨u₀, hu₀_mem, hu₀_root⟩ :=
    intermediate_value_Icc hu_lt.le hG_cont.continuousOn ⟨hGlo.le, hGhi.le⟩
  have hu₀_Ioo : u₀ ∈ Ioo (wLo ^ 2) (wHi ^ 2) := by
    refine ⟨lt_of_le_of_ne hu₀_mem.1 ?_, lt_of_le_of_ne hu₀_mem.2 ?_⟩
    · intro h; rw [h] at hGlo; dsimp [G] at hu₀_root; linarith
    · intro h; rw [← h] at hGhi; dsimp [G] at hu₀_root; linarith
  have hu₀_pos : 0 < u₀ := (sq_pos_of_pos hwLo).trans hu₀_Ioo.1
  let ω₀ : ℝ := Real.sqrt u₀
  have hω₀_Ioo : ω₀ ∈ Ioo wLo wHi := by
    constructor
    · rw [← Real.sqrt_sq hwLo.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg wLo) hu₀_Ioo.1
    · rw [← Real.sqrt_sq (hwLo.trans hw_lt).le]
      exact Real.sqrt_lt_sqrt hu₀_pos.le hu₀_Ioo.2
  have hω₀_pos : 0 < ω₀ := hwLo.trans hω₀_Ioo.1
  have hω₀_sq : ω₀ ^ 2 = u₀ := Real.sq_sqrt hu₀_pos.le
  have hP_zero : cournotPoly α₀ α₁ β₀ β₁ a b c d ω₀ = 0 := by
    rw [cournotPoly_eq_Q_mul_reduced, hω₀_sq]
    change cournotQ a b c d ω₀ * G u₀ = 0
    rw [hu₀_root, mul_zero]
  have hQ_pos : 0 < cournotQ a b c d ω₀ := hQ_on ω₀ hω₀_pos
  have hderiv_pos : 0 < deriv G (ω₀ ^ 2) := by
    rw [hω₀_sq]
    exact hderiv_on u₀ hu₀_Ioo.1 hu₀_Ioo.2
  have hcross_res := isDelayDepStable_of_cournotPoly_crossing h0 hq hω₀_pos hP_zero hQ_pos.ne'
    hderiv_pos
  obtain ⟨τ₀, hτ₀_pos, hτ₀_lt, hq_τ₀⟩ := hcross_res.2
  have hq_τ₀' : cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ₀ (Complex.I * (ω₀ : ℂ)) = 0 := by
    rw [← hq]; exact hq_τ₀
  obtain ⟨hdz_ne, hcross⟩ :=
    re_neg_div_cournotQuasipoly_pos_of_deriv_reducedPoly_pos hω₀_pos hQ_pos.ne' hq_τ₀' hderiv_pos
  have hfn_z : cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ₀ = delayCharQuasipoly A B τ₀ :=
    funext fun z ↦ (hq τ₀ z).symm
  have hq_z :=
    hfn_z ▸ hasDerivAt_cournotQuasipoly_z α₀ α₁ β₀ β₁ a b c d τ₀ (Complex.I * (ω₀ : ℂ))
  have hfn_τ : (fun τ ↦ cournotQuasipoly α₀ α₁ β₀ β₁ a b c d τ (Complex.I * (ω₀ : ℂ))) =
      fun τ ↦ delayCharQuasipoly A B τ (Complex.I * (ω₀ : ℂ)) :=
    funext fun τ ↦ (hq τ (Complex.I * (ω₀ : ℂ))).symm
  have hq_τ :=
    hfn_τ ▸ hasDerivAt_cournotQuasipoly_tau α₀ α₁ β₀ β₁ a b c d τ₀ (Complex.I * (ω₀ : ℂ))
  obtain ⟨τ₁, hτ₁_Ioo, z₁, hz₁_re, hz₁_eq⟩ :=
    exists_delay_root_re_pos_of_transverse_crossing hq_z hq_τ hq_τ₀ hdz_ne hcross 1 zero_lt_one
  have hnot_indep : ¬ IsDelayIndepStable A B := fun hind ↦
    absurd (hind τ₀ hτ₀_pos.le (Complex.I * (ω₀ : ℂ)) hq_τ₀) (by simp)
  exact ⟨⟨ω₀, hω₀_Ioo, τ₀, ⟨hτ₀_pos, hτ₀_lt⟩, hq_τ₀,
    τ₁, hτ₀_pos.trans hτ₁_Ioo.1, z₁, hz₁_re, hz₁_eq⟩, hcross_res.1, hnot_indep⟩

private lemma asymmetric_reducedPoly_eq (u : ℝ) :
    cournotReducedPoly 600 (-295) 24000 (-4150) 1020 (-900) 900 9000 u =
      u ^ 4 + 17260325 * u ^ 3 + 631853822500 * u ^ 2 -
        29310480000000 * u + 141750000000000 := by
  rw [cournotReducedPoly_def]
  ring

private lemma asymmetric_audit_reducedPoly_eq (u : ℝ) :
    cournotReducedPoly 4800 (-328) 600 (-706) 1080 (-9600) (-219) 240 u =
      u ^ 4 + 595220 * u ^ 3 - 7197138176 * u ^ 2 +
        7004321280000 * u + 2985984000000 := by
  rw [cournotReducedPoly_def]
  ring

/-- Counterexample witness isolating $k_3 \ne k_4$ in the delay-independent regime:
the Assumption B duopoly with $(c_1, \mu, s, \sigma, q_1, q_2, k_1, k_2, k_3, k_4) =
(1, 4, 40, 3/4, 1/2, 1/2, 1, 1, 1, 10)$ satisfies every standing assumption (strictly decreasing
inverse demand, strictly increasing and strictly convex penalty with $F(0)=0$, strictly increasing
convex linear costs, $\sigma \in (0, 1)$, $q_1 = q_2 \in (0, 1)$, $k_1 = k_2 > 0$, $k_3, k_4 > 0$),
has $\mu = 4 \in [3 - 2\sqrt{2}, 3 + 2\sqrt{2}]$, positive equilibrium, exact Fréchet linearization
$(A, B)$, and Hurwitz-stable $A + B$, yet admits a crossing root $\omega_0 \in (6, 7)$, an unstable
characteristic root with $\mathrm{Re}(z) > 0$ at some delay $\tau > 0$, and fails delay-independent
stability. -/
theorem erratum_corollary_delayDep_asymmetric_counterexample :
    let D := Duopoly.assumptionB 1 4 40 (3 / 4) (1 / 2) (1 / 2) 1 1 1 10
    let x := Duopoly.assumptionBEq 1 4 40 (3 / 4) (1 / 2) (1 / 2)
    let A := Duopoly.linMatAB 1 4 40 (3 / 4) (1 / 2) (1 / 2) 1 1 1 10
    let B := Duopoly.linMatBB 1 4 40 (3 / 4) (1 / 2) (1 / 2) 1 1 1 10
    ((4 : ℝ) ∈ Icc (3 - 2 * Real.sqrt 2) (3 + 2 * Real.sqrt 2)) ∧
    (∀ y > 0, HasDerivAt D.invDemand (-(y ^ 2)⁻¹) y ∧ -(y ^ 2)⁻¹ < 0) ∧
    (D.penalty 0 = 0 ∧ (∀ u : ℝ, HasDerivAt D.penalty (30 * u) u) ∧
      (∀ u > 0, 0 < 30 * u) ∧ (∀ u : ℝ, HasDerivAt (fun t ↦ 30 * t) 30 u ∧ 0 < (30 : ℝ))) ∧
    ((∀ t : ℝ, HasDerivAt D.cost₁ 1 t ∧ 0 < (1 : ℝ)) ∧
      (∀ t : ℝ, HasDerivAt D.cost₂ 4 t ∧ 0 < (4 : ℝ))) ∧
    (x = ![1 / 25, 1 / 100, 31 / 40, 7 / 40] ∧ ∀ i : Fin 4, 0 < x i) ∧
    D.IsEquilibrium (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 40 * (3 / 4) * u) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ 4 * (1 : ℝ)) x ∧
    (A + B).IsHurwitzStable ∧
    (∃ ω₀ ∈ Ioo (6 : ℝ) 7, ∃ τ₀ ∈ Ioo 0 (2 * Real.pi / ω₀),
      delayCharQuasipoly A B τ₀ (Complex.I * (ω₀ : ℂ)) = 0 ∧
      ∃ τ > 0, ∃ z : ℂ, 0 < z.re ∧ delayCharQuasipoly A B τ z = 0) ∧
    IsDelayDepStable A B ∧
    ¬ IsDelayIndepStable A B := by
  dsimp only
  let D := Duopoly.assumptionB 1 4 40 (3 / 4) (1 / 2) (1 / 2) 1 1 1 10
  let x := Duopoly.assumptionBEq 1 4 40 (3 / 4) (1 / 2) (1 / 2)
  let A := Duopoly.linMatAB 1 4 40 (3 / 4) (1 / 2) (1 / 2) 1 1 1 10
  let B := Duopoly.linMatBB 1 4 40 (3 / 4) (1 / 2) (1 / 2) 1 1 1 10
  have hμ_mem : (4 : ℝ) ∈ Icc (3 - 2 * Real.sqrt 2) (3 + 2 * Real.sqrt 2) := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    constructor <;> nlinarith
  have hp_valid : ∀ y > 0, HasDerivAt D.invDemand (-(y ^ 2)⁻¹) y ∧ -(y ^ 2)⁻¹ < 0 := by
    intro y hy
    have hfn : D.invDemand = fun t : ℝ ↦ t⁻¹ := by
      ext t; simp only [D, Duopoly.assumptionB_def, Duopoly.assumptionA_invDemand]
    rw [hfn]
    exact ⟨hasDerivAt_inv hy.ne', neg_neg_of_pos (inv_pos.mpr (sq_pos_of_pos hy))⟩
  have hF_valid : D.penalty 0 = 0 ∧ (∀ u : ℝ, HasDerivAt D.penalty (30 * u) u) ∧
      (∀ u > 0, 0 < 30 * u) ∧ (∀ u : ℝ, HasDerivAt (fun t ↦ 30 * t) 30 u ∧ 0 < (30 : ℝ)) := by
    have hfn : D.penalty = fun u : ℝ ↦ 15 * u ^ 2 := by
      ext u; simp only [D, Duopoly.assumptionB_def, Duopoly.assumptionA_penalty]; ring
    refine ⟨by rw [hfn]; norm_num, fun u ↦ ?_, fun u hu ↦ by linarith, fun u ↦ ?_⟩
    · rw [hfn]
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
        simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hasDerivAt_pow 2 u
      convert hsq.const_mul 15 using 1
      ring
    · exact ⟨by simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul (30 : ℝ),
        by norm_num⟩
  have hC_valid : (∀ t : ℝ, HasDerivAt D.cost₁ 1 t ∧ 0 < (1 : ℝ)) ∧
      (∀ t : ℝ, HasDerivAt D.cost₂ 4 t ∧ 0 < (4 : ℝ)) := by
    have hfn₁ : D.cost₁ = fun t : ℝ ↦ t := by
      ext t; simp only [D, Duopoly.assumptionB_def, Duopoly.assumptionA_cost₁]; ring
    have hfn₂ : D.cost₂ = fun t : ℝ ↦ 4 * t := by
      ext t; simp only [D, Duopoly.assumptionB_def, Duopoly.assumptionA_cost₂]; ring
    refine ⟨fun t ↦ ⟨?_, by norm_num⟩, fun t ↦ ⟨?_, by norm_num⟩⟩
    · rw [hfn₁]; exact hasDerivAt_id t
    · rw [hfn₂]; simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (4 : ℝ)
  have hx_vec : x = ![1 / 25, 1 / 100, 31 / 40, 7 / 40] := by
    ext i
    fin_cases i
    · change Duopoly.assumptionBEq 1 4 40 (3 / 4) (1 / 2) (1 / 2) 0 = 1 / 25
      simp only [Duopoly.assumptionBEq_zero]; norm_num
    · change Duopoly.assumptionBEq 1 4 40 (3 / 4) (1 / 2) (1 / 2) 1 = 1 / 100
      simp only [Duopoly.assumptionBEq_one]; norm_num
    · change Duopoly.assumptionBEq 1 4 40 (3 / 4) (1 / 2) (1 / 2) 2 = 31 / 40
      simp only [Duopoly.assumptionBEq_two]; norm_num
    · change Duopoly.assumptionBEq 1 4 40 (3 / 4) (1 / 2) (1 / 2) 3 = 7 / 40
      simp only [Duopoly.assumptionBEq_three]; norm_num
  have hx_pos : ∀ i : Fin 4, 0 < x i := by
    rw [hx_vec]; intro i; fin_cases i <;> norm_num
  have heq : D.IsEquilibrium (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 40 * (3 / 4) * u) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ 4 * (1 : ℝ)) x :=
    Duopoly.isEquilibrium_assumptionBEq (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h0 : (A + B).IsHurwitzStable :=
    isHurwitzStable_assumptionB_zero_delay (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hq : ∀ τ : ℝ, ∀ z : ℂ,
      delayCharQuasipoly A B τ z =
        cournotQuasipoly 600 (-295) 24000 (-4150) 1020 (-900) 900 9000 τ z := by
    intro τ z
    rw [delayCharQuasipoly_assumptionB_eq (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    congr 1 <;> norm_num [regimeAlpha0_def, regimeAlpha1_def, regimeBeta0_def, regimeBeta1_def,
      regimeA_def, regimeB_def, regimeC_def, regimeD_def]
  have hcross := exists_crossing_and_unstable_root_of_reducedPoly_sign_change h0 hq
    (wLo := 6) (wHi := 7) (by norm_num) (by norm_num)
    (by rw [asymmetric_reducedPoly_eq]; norm_num)
    (by rw [asymmetric_reducedPoly_eq]; norm_num)
    (fun u hu_lo _ ↦ by
      rw [(hasDerivAt_cournotReducedPoly 600 (-295) 24000 (-4150) 1020 (-900) 900 9000 u).deriv]
      have heq_d :
          (2 * (u - 600) + (-295) ^ 2) * ((u - 24000) ^ 2 + (-4150) ^ 2 * u) +
            ((u - 600) ^ 2 + (-295) ^ 2 * u) * (2 * (u - 24000) + (-4150) ^ 2) -
            (900 ^ 2 * (1020 ^ 2 * u + (-900) ^ 2) + (900 ^ 2 * u + 9000 ^ 2) * 1020 ^ 2) =
          4 * u ^ 3 + 3 * 17260325 * u ^ 2 + (2 * 631853822500 * u - 29310480000000) := by
        ring
      rw [heq_d]
      have hu_pos : 0 < u := lt_trans (by norm_num) hu_lo
      have hlin : 0 < 2 * 631853822500 * u - 29310480000000 := by linarith
      have hcub : 0 < 4 * u ^ 3 + 3 * 17260325 * u ^ 2 := by positivity
      linarith)
    (fun ω _ ↦ by rw [cournotQ_def]; positivity)
  exact ⟨hμ_mem, hp_valid, hF_valid, hC_valid, ⟨hx_vec, hx_pos⟩, heq, h0,
    hcross.1, hcross.2.1, hcross.2.2⟩

/-- Counterexample witness isolating $q_1 \ne q_2$ in the delay-independent regime:
the Assumption B duopoly with $(c_1, \mu, s, \sigma, q_1, q_2, k_1, k_2, k_3, k_4) =
(1, 5, 420, 1/21, 4/5, 1/50, 200/21, 200/21, 5/2, 5/2)$ satisfies every standing assumption
(strictly decreasing inverse demand, strictly increasing and strictly convex penalty with
$F(0)=0$, strictly increasing convex linear costs, $\sigma \in (0, 1)$, $q_1, q_2 \in (0, 1)$,
$k_1 = k_2 > 0$, $k_3 = k_4 > 0$), has $\mu = 5 \in [3 - 2\sqrt{2}, 3 + 2\sqrt{2}]$, positive
equilibrium coordinates, and Hurwitz-stable $A + B$, yet admits a crossing root
$\omega_0 \in (103, 104)$, an unstable characteristic root with $\mathrm{Re}(z) > 0$ at some delay
$\tau > 0$, and fails delay-independent stability. -/
theorem erratum_corollary_delayDep_asymmetric_audit_counterexample :
    let D := Duopoly.assumptionB 1 5 420 (1 / 21) (4 / 5) (1 / 50) (200 / 21) (200 / 21)
      (5 / 2) (5 / 2)
    let x := Duopoly.assumptionBEq 1 5 420 (1 / 21) (4 / 5) (1 / 50)
    let A := Duopoly.linMatAB 1 5 420 (1 / 21) (4 / 5) (1 / 50) (200 / 21) (200 / 21)
      (5 / 2) (5 / 2)
    let B := Duopoly.linMatBB 1 5 420 (1 / 21) (4 / 5) (1 / 50) (200 / 21) (200 / 21)
      (5 / 2) (5 / 2)
    ((5 : ℝ) ∈ Icc (3 - 2 * Real.sqrt 2) (3 + 2 * Real.sqrt 2)) ∧
    (∀ y > 0, HasDerivAt D.invDemand (-(y ^ 2)⁻¹) y ∧ -(y ^ 2)⁻¹ < 0) ∧
    (D.penalty 0 = 0 ∧ (∀ u : ℝ, HasDerivAt D.penalty (20 * u) u) ∧
      (∀ u > 0, 0 < 20 * u) ∧ (∀ u : ℝ, HasDerivAt (fun t ↦ 20 * t) 20 u ∧ 0 < (20 : ℝ))) ∧
    ((∀ t : ℝ, HasDerivAt D.cost₁ 1 t ∧ 0 < (1 : ℝ)) ∧
      (∀ t : ℝ, HasDerivAt D.cost₂ 5 t ∧ 0 < (5 : ℝ))) ∧
    (x = ![25 / 189, 5 / 189, 1399 / 1680, 1 / 20] ∧ ∀ i : Fin 4, 0 < x i) ∧
    D.IsEquilibrium (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 420 * (1 / 21) * u) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ 5 * (1 : ℝ)) x ∧
    (A + B).IsHurwitzStable ∧
    (∃ ω₀ ∈ Ioo (103 : ℝ) 104, ∃ τ₀ ∈ Ioo 0 (2 * Real.pi / ω₀),
      delayCharQuasipoly A B τ₀ (Complex.I * (ω₀ : ℂ)) = 0 ∧
      ∃ τ > 0, ∃ z : ℂ, 0 < z.re ∧ delayCharQuasipoly A B τ z = 0) ∧
    IsDelayDepStable A B ∧
    ¬ IsDelayIndepStable A B := by
  dsimp only
  let D := Duopoly.assumptionB 1 5 420 (1 / 21) (4 / 5) (1 / 50) (200 / 21) (200 / 21)
    (5 / 2) (5 / 2)
  let x := Duopoly.assumptionBEq 1 5 420 (1 / 21) (4 / 5) (1 / 50)
  let A := Duopoly.linMatAB 1 5 420 (1 / 21) (4 / 5) (1 / 50) (200 / 21) (200 / 21)
    (5 / 2) (5 / 2)
  let B := Duopoly.linMatBB 1 5 420 (1 / 21) (4 / 5) (1 / 50) (200 / 21) (200 / 21)
    (5 / 2) (5 / 2)
  have hμ_mem : (5 : ℝ) ∈ Icc (3 - 2 * Real.sqrt 2) (3 + 2 * Real.sqrt 2) := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    constructor <;> nlinarith
  have hp_valid : ∀ y > 0, HasDerivAt D.invDemand (-(y ^ 2)⁻¹) y ∧ -(y ^ 2)⁻¹ < 0 := by
    intro y hy
    have hfn : D.invDemand = fun t : ℝ ↦ t⁻¹ := by
      ext t; simp only [D, Duopoly.assumptionB_def, Duopoly.assumptionA_invDemand]
    rw [hfn]
    exact ⟨hasDerivAt_inv hy.ne', neg_neg_of_pos (inv_pos.mpr (sq_pos_of_pos hy))⟩
  have hF_valid : D.penalty 0 = 0 ∧ (∀ u : ℝ, HasDerivAt D.penalty (20 * u) u) ∧
      (∀ u > 0, 0 < 20 * u) ∧ (∀ u : ℝ, HasDerivAt (fun t ↦ 20 * t) 20 u ∧ 0 < (20 : ℝ)) := by
    have hfn : D.penalty = fun u : ℝ ↦ 10 * u ^ 2 := by
      ext u; simp only [D, Duopoly.assumptionB_def, Duopoly.assumptionA_penalty]; ring
    refine ⟨by rw [hfn]; norm_num, fun u ↦ ?_, fun u hu ↦ by linarith, fun u ↦ ?_⟩
    · rw [hfn]
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
        simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hasDerivAt_pow 2 u
      convert hsq.const_mul 10 using 1
      ring
    · exact ⟨by simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul (20 : ℝ),
        by norm_num⟩
  have hC_valid : (∀ t : ℝ, HasDerivAt D.cost₁ 1 t ∧ 0 < (1 : ℝ)) ∧
      (∀ t : ℝ, HasDerivAt D.cost₂ 5 t ∧ 0 < (5 : ℝ)) := by
    have hfn₁ : D.cost₁ = fun t : ℝ ↦ t := by
      ext t; simp only [D, Duopoly.assumptionB_def, Duopoly.assumptionA_cost₁]; ring
    have hfn₂ : D.cost₂ = fun t : ℝ ↦ 5 * t := by
      ext t; simp only [D, Duopoly.assumptionB_def, Duopoly.assumptionA_cost₂]; ring
    refine ⟨fun t ↦ ⟨?_, by norm_num⟩, fun t ↦ ⟨?_, by norm_num⟩⟩
    · rw [hfn₁]; exact hasDerivAt_id t
    · rw [hfn₂]; simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (5 : ℝ)
  have hx_vec : x = ![25 / 189, 5 / 189, 1399 / 1680, 1 / 20] := by
    ext i
    fin_cases i
    · change Duopoly.assumptionBEq 1 5 420 (1 / 21) (4 / 5) (1 / 50) 0 = 25 / 189
      simp only [Duopoly.assumptionBEq_zero]; norm_num
    · change Duopoly.assumptionBEq 1 5 420 (1 / 21) (4 / 5) (1 / 50) 1 = 5 / 189
      simp only [Duopoly.assumptionBEq_one]; norm_num
    · change Duopoly.assumptionBEq 1 5 420 (1 / 21) (4 / 5) (1 / 50) 2 = 1399 / 1680
      simp only [Duopoly.assumptionBEq_two]; norm_num
    · change Duopoly.assumptionBEq 1 5 420 (1 / 21) (4 / 5) (1 / 50) 3 = 1 / 20
      simp only [Duopoly.assumptionBEq_three]; norm_num
  have hx_pos : ∀ i : Fin 4, 0 < x i := by
    rw [hx_vec]; intro i; fin_cases i <;> norm_num
  have heq : D.IsEquilibrium (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 420 * (1 / 21) * u) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ 5 * (1 : ℝ)) x :=
    Duopoly.isEquilibrium_assumptionBEq (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h0 : (A + B).IsHurwitzStable :=
    isHurwitzStable_assumptionB_zero_delay (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hq : ∀ τ : ℝ, ∀ z : ℂ,
      delayCharQuasipoly A B τ z =
        cournotQuasipoly 4800 (-328) 600 (-706) 1080 (-9600) (-219) 240 τ z := by
    intro τ z
    rw [delayCharQuasipoly_assumptionB_eq (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    congr 1 <;> norm_num [regimeAlpha0_def, regimeAlpha1_def, regimeBeta0_def, regimeBeta1_def,
      regimeA_def, regimeB_def, regimeC_def, regimeD_def]
  have hcross := exists_crossing_and_unstable_root_of_reducedPoly_sign_change h0 hq
    (wLo := 103) (wHi := 104) (by norm_num) (by norm_num)
    (by rw [asymmetric_audit_reducedPoly_eq]; norm_num)
    (by rw [asymmetric_audit_reducedPoly_eq]; norm_num)
    (fun u hu_lo hu_hi ↦ by
      rw [(hasDerivAt_cournotReducedPoly 4800 (-328) 600 (-706) 1080 (-9600) (-219) 240 u).deriv]
      have heq_d :
          (2 * (u - 4800) + (-328) ^ 2) * ((u - 600) ^ 2 + (-706) ^ 2 * u) +
            ((u - 4800) ^ 2 + (-328) ^ 2 * u) * (2 * (u - 600) + (-706) ^ 2) -
            ((-219) ^ 2 * (1080 ^ 2 * u + (-9600) ^ 2) +
              ((-219) ^ 2 * u + 240 ^ 2) * 1080 ^ 2) =
          4 * u ^ 3 + (3 * 595220 * u ^ 2 - 2 * 7197138176 * u + 7004321280000) := by
        ring
      rw [heq_d]
      have hu_pos : 0 < u := lt_trans (by norm_num) hu_lo
      have hquad : 0 < 3 * 595220 * u ^ 2 - 2 * 7197138176 * u + 7004321280000 := by
        nlinarith [hu_lo, hu_hi]
      have hcub : 0 < 4 * u ^ 3 := by positivity
      linarith)
    (fun ω _ ↦ by rw [cournotQ_def]; positivity)
  exact ⟨hμ_mem, hp_valid, hF_valid, hC_valid, ⟨hx_vec, hx_pos⟩, heq, h0,
    hcross.1, hcross.2.1, hcross.2.2⟩

/-- Sign discrepancy for the parameter $d$ at $\mu = 10$: the exact determinant
$B_{10} A_{33} - B_{30} A_{13}$ equals $11/5$, whereas the formula with denominator $-1 + \sigma$
evaluates to $-11/5$. -/
theorem erratum_parameter_d_sign :
    let A := Duopoly.simulationLinMatA 10
    let B := Duopoly.simulationLinMatB 10
    let dPrinted := (1 : ℝ) * (1 / 10) ^ 2 * 40 * (1 / 2) * 1 * (1 / 10) *
      (10 - 1) * (10 + 1) / (-1 + 1 / 10)
    B 1 0 * A 3 3 - B 3 0 * A 1 3 = 11 / 5 ∧
    regimeD (1 / 10) 10 40 (1 / 10) (1 / 2) 1 1 = 11 / 5 ∧
    dPrinted = -(11 / 5) ∧
    B 1 0 * A 3 3 - B 3 0 * A 1 3 ≠ dPrinted := by
  have hAB := Duopoly.simulationLinMatA_and_B_eq (μ := 10) (by norm_num)
  have h1 : Duopoly.simulationLinMatB 10 1 0 * Duopoly.simulationLinMatA 10 3 3 -
      Duopoly.simulationLinMatB 10 3 0 * Duopoly.simulationLinMatA 10 1 3 = 11 / 5 := by
    rw [hAB.1, hAB.2]
    norm_num
  have h2 : regimeD (1 / 10) 10 40 (1 / 10) (1 / 2) 1 1 = 11 / 5 := by
    rw [regimeD_def]; norm_num
  have h3 : (1 : ℝ) * (1 / 10) ^ 2 * 40 * (1 / 2) * 1 * (1 / 10) *
      (10 - 1) * (10 + 1) / (-1 + 1 / 10) = -(11 / 5) := by
    norm_num
  exact ⟨h1, h2, h3, by linarith⟩

/-- Index discrepancy for $z_2^*$: on the Assumption B duopoly with
$q_1 = 1/2 \ne 1/4 = q_2$, substituting $q_1$ in place of $q_2$ inside $z_2^*$ fails the
equilibrium equation $G(x^*, x^*) = 0$. -/
theorem erratum_equilibrium_z2_index :
    let D := Duopoly.assumptionB 1 1 40 (1 / 10) (1 / 2) (1 / 4) 1 1 1 1
    let xExact := Duopoly.assumptionBEq 1 1 40 (1 / 10) (1 / 2) (1 / 4)
    let xPrinted : Fin 4 → ℝ := ![9 / 40, 9 / 40, 19 / 40, 19 / 40]
    D.IsEquilibrium (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 40 * (1 / 10) * u) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ 1 * (1 : ℝ)) xExact ∧
    xPrinted 3 ≠ xExact 3 ∧
    D.delayRHS (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 40 * (1 / 10) * u) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ 1 * (1 : ℝ)) xPrinted xPrinted 3 = -(1 / 20) ∧
    ¬ D.IsEquilibrium (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 40 * (1 / 10) * u) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ 1 * (1 : ℝ)) xPrinted := by
  let D := Duopoly.assumptionB 1 1 40 (1 / 10) (1 / 2) (1 / 4) 1 1 1 1
  let xExact := Duopoly.assumptionBEq 1 1 40 (1 / 10) (1 / 2) (1 / 4)
  let xPrinted : Fin 4 → ℝ := ![9 / 40, 9 / 40, 19 / 40, 19 / 40]
  have heq : D.IsEquilibrium (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 40 * (1 / 10) * u) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ 1 * (1 : ℝ)) xExact :=
    Duopoly.isEquilibrium_assumptionBEq (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hdiff : xPrinted 3 ≠ xExact 3 := by
    change (19 / 40 : ℝ) ≠ Duopoly.assumptionBEq 1 1 40 (1 / 10) (1 / 2) (1 / 4) 3
    rw [Duopoly.assumptionBEq_three]
    norm_num
  have hrhs3 : D.delayRHS (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 40 * (1 / 10) * u) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ 1 * (1 : ℝ)) xPrinted xPrinted 3 = -(1 / 20) := by
    simp only [D, Duopoly.delayRHS_three, Duopoly.grad₂Z_def, Duopoly.assumptionB_def,
      Duopoly.assumptionA_speed₄, Duopoly.assumptionA_auditProb₂, Duopoly.assumptionA_taxRate,
      Duopoly.assumptionA_invDemand, xPrinted, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_three]
    norm_num
  have hnot : ¬ D.IsEquilibrium (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 40 * (1 / 10) * u)
      (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1 * (1 : ℝ)) xPrinted := by
    intro h
    rw [Duopoly.isEquilibrium_iff, funext_iff] at h
    have h3 := h 3
    rw [hrhs3, Pi.zero_apply] at h3
    norm_num at h3
  exact ⟨heq, hdiff, hrhs3, hnot⟩

/-- Quadrant and period discrepancy for the crossing delay formula:
on the $\mu = 10$ benchmark model, at the crossing frequency $\omega_0 \in (0.37887, 0.37888)$ we
have $N_1(\omega_0) < 0 < N_2(\omega_0)$, so the $n = 0$ formula
$\omega_0^{-1}\tan^{-1}(N_2(\omega_0)/N_1(\omega_0))$ is strictly negative and the $n = 2$ branch
$\omega_0^{-1}(\tan^{-1}(N_2(\omega_0)/N_1(\omega_0)) + 2\pi) > 0$ fails
$q(i\omega_0, \tau) = 0$. -/
theorem erratum_arctan_branch_delay :
    let α₀ : ℝ := 22 / 45
    let α₁ : ℝ := -(919 / 405)
    let β₀ : ℝ := 44 / 9
    let β₁ : ℝ := -(560 / 81)
    let a : ℝ := 1091 / 810
    let b : ℝ := -(11 / 5)
    let c : ℝ := -(691 / 810)
    let d : ℝ := 11 / 5
    ∃ ω₀ ∈ Ioo (37887 / 100000 : ℝ) (37888 / 100000),
      let r := cournotN₂ α₀ α₁ β₀ β₁ a b c d ω₀ / cournotN₁ α₀ α₁ β₀ β₁ a b c d ω₀
      Real.arctan r / ω₀ < 0 ∧
      0 < (Real.arctan r + 2 * Real.pi) / ω₀ ∧
      delayCharQuasipoly (Duopoly.simulationLinMatA 10) (Duopoly.simulationLinMatB 10)
        ((Real.arctan r + 2 * Real.pi) / ω₀) (Complex.I * (ω₀ : ℂ)) ≠ 0 := by
  obtain ⟨ω₀, hω₀_Ioo, _, _, hP_zero, hQ_pos, hN₁_neg, hN₂_pos, _, _, _, _, _⟩ :=
    simulation_mu_ten_crossing
  have hω₀_pos : 0 < ω₀ := lt_trans (by norm_num) hω₀_Ioo.1
  let α₀ : ℝ := 22 / 45
  let α₁ : ℝ := -(919 / 405)
  let β₀ : ℝ := 44 / 9
  let β₁ : ℝ := -(560 / 81)
  let a : ℝ := 1091 / 810
  let b : ℝ := -(11 / 5)
  let c : ℝ := -(691 / 810)
  let d : ℝ := 11 / 5
  let r : ℝ := cournotN₂ α₀ α₁ β₀ β₁ a b c d ω₀ / cournotN₁ α₀ α₁ β₀ β₁ a b c d ω₀
  have hr_neg : r < 0 := div_neg_of_pos_of_neg hN₂_pos hN₁_neg
  have harc_neg : Real.arctan r < 0 := Real.arctan_lt_zero.mpr hr_neg
  have h0_neg : Real.arctan r / ω₀ < 0 := div_neg_of_neg_of_pos harc_neg hω₀_pos
  have h2_pos : 0 < (Real.arctan r + 2 * Real.pi) / ω₀ := by
    have hgt : -(Real.pi / 2) < Real.arctan r := Real.neg_pi_div_two_lt_arctan r
    have hnum : 0 < Real.arctan r + 2 * Real.pi := by linarith [Real.pi_pos]
    exact div_pos hnum hω₀_pos
  have hne : delayCharQuasipoly (Duopoly.simulationLinMatA 10) (Duopoly.simulationLinMatB 10)
      ((Real.arctan r + 2 * Real.pi) / ω₀) (Complex.I * (ω₀ : ℂ)) ≠ 0 := by
    intro hz
    have hq_sim : delayCharQuasipoly (Duopoly.simulationLinMatA 10) (Duopoly.simulationLinMatB 10)
        ((Real.arctan r + 2 * Real.pi) / ω₀) (Complex.I * (ω₀ : ℂ)) =
        cournotQuasipoly α₀ α₁ β₀ β₁ a b c d
          ((Real.arctan r + 2 * Real.pi) / ω₀) (Complex.I * (ω₀ : ℂ)) := by
      rw [delayCharQuasipoly_simulation_eq (by norm_num)]
      congr 1 <;> norm_num [α₀, α₁, β₀, β₁, a, b, c, d]
    rw [hq_sim, cournotQuasipoly_mul_I_eq_zero_iff hQ_pos.ne'] at hz
    have hcos_neg : Real.cos (ω₀ * ((Real.arctan r + 2 * Real.pi) / ω₀)) < 0 := by
      rw [hz.1]
      exact div_neg_of_neg_of_pos hN₁_neg hQ_pos
    have hmul : ω₀ * ((Real.arctan r + 2 * Real.pi) / ω₀) = Real.arctan r + 2 * Real.pi :=
      mul_div_cancel₀ _ hω₀_pos.ne'
    have hcos_pos : 0 < Real.cos (ω₀ * ((Real.arctan r + 2 * Real.pi) / ω₀)) := by
      rw [hmul, Real.cos_add_two_pi, Real.cos_arctan]
      exact one_div_pos.mpr (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (sq_nonneg r)))
    linarith
  exact ⟨ω₀, hω₀_Ioo, h0_neg, h2_pos, hne⟩

/-- Delayed argument discrepancy in $\partial P_2/\partial x_2$:
on the $\mu = 10$ benchmark model, `D.grad₂X` is the exact partial derivative of `D.profit₂` with
respect to $x_2$, whereas evaluating the expression with $p'(x_1 + x_2)$ instead of
$p'(x_{1\tau} + x_2)$ at $(x_1, x_{1\tau}, x_2, z_2) = (2, 1, 1, 1/4)$ disagrees strictly
($-33/40 \ne -71/80$). -/
theorem erratum_eq15_grad2x_delay_arg :
    let D := Duopoly.simulationDuopoly 10
    let x : Fin 4 → ℝ := ![2, 1, 1 / 4, 1 / 4]
    let xτ : Fin 4 → ℝ := ![1, 0, 0, 0]
    let p : ℝ → ℝ := fun y ↦ y⁻¹
    let p' : ℝ → ℝ := fun y ↦ -(y ^ 2)⁻¹
    let F' : ℝ → ℝ := fun u ↦ 4 * u
    let c₂' : ℝ → ℝ := fun _ ↦ 1
    let printedCoord1 := D.speed₂ *
      ((1 - D.auditProb₂ * D.taxRate -
          D.auditProb₂ * F' (x 1 * p (xτ 0 + x 1) - x 3)) *
        (p (xτ 0 + x 1) + x 1 * p' (x 0 + x 1)) - c₂' (x 1))
    HasDerivAt (fun t ↦ D.profit₂ (xτ 0) t (x 3)) (D.grad₂X p' F' c₂' (xτ 0) (x 1) (x 3)) (x 1) ∧
    D.delayRHS p' F' (fun _ ↦ 1 / 10) c₂' x xτ 1 = -(71 / 80) ∧
    printedCoord1 = -(33 / 40) ∧
    D.delayRHS p' F' (fun _ ↦ 1 / 10) c₂' x xτ 1 ≠ printedCoord1 := by
  dsimp only
  let D := Duopoly.simulationDuopoly 10
  let x : Fin 4 → ℝ := ![2, 1, 1 / 4, 1 / 4]
  let xτ : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hp : HasDerivAt D.invDemand (-((xτ 0 + x 1) ^ 2)⁻¹) (xτ 0 + x 1) := by
    have hfn : D.invDemand = fun t : ℝ ↦ t⁻¹ := by
      ext t; simp only [D, Duopoly.simulationDuopoly_def, Duopoly.assumptionB_def,
        Duopoly.assumptionA_invDemand]
    rw [hfn]
    exact hasDerivAt_inv (by norm_num [x, xτ])
  have hF : HasDerivAt D.penalty (4 * (x 1 * D.invDemand (xτ 0 + x 1) - x 3))
      (x 1 * D.invDemand (xτ 0 + x 1) - x 3) := by
    have hfn : D.penalty = fun u : ℝ ↦ 2 * u ^ 2 := by
      ext u; simp only [D, Duopoly.simulationDuopoly_def, Duopoly.assumptionB_def,
        Duopoly.assumptionA_penalty]; ring
    rw [hfn]
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2)
        (2 * (x 1 * D.invDemand (xτ 0 + x 1) - x 3))
        (x 1 * D.invDemand (xτ 0 + x 1) - x 3) := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
        hasDerivAt_pow 2 (x 1 * D.invDemand (xτ 0 + x 1) - x 3)
    convert hsq.const_mul 2 using 1
    ring
  have hc₂ : HasDerivAt D.cost₂ 1 (x 1) := by
    have hfn : D.cost₂ = fun t : ℝ ↦ t := by
      ext t; simp only [D, Duopoly.simulationDuopoly_def, Duopoly.assumptionB_def,
        Duopoly.assumptionA_cost₂]; ring
    rw [hfn]
    exact hasDerivAt_id (x 1)
  have hderiv := D.hasDerivAt_profit₂_x₂
    (p' := fun y ↦ -(y ^ 2)⁻¹) (F' := fun u ↦ 4 * u) (c₂' := fun _ ↦ 1) hp hF hc₂
  have h1 : D.delayRHS (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ 4 * u) (fun _ ↦ 1 / 10) (fun _ ↦ 1)
      x xτ 1 = -(71 / 80) := by
    simp only [D, Duopoly.delayRHS_one, Duopoly.grad₂X_def, Duopoly.simulationDuopoly_def,
      Duopoly.assumptionB_def, Duopoly.assumptionA_speed₂, Duopoly.assumptionA_auditProb₂,
      Duopoly.assumptionA_taxRate, Duopoly.assumptionA_invDemand, x, xτ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_three]
    norm_num
  have h2 : D.speed₂ *
      ((1 - D.auditProb₂ * D.taxRate -
          D.auditProb₂ * (4 * (x 1 * (xτ 0 + x 1)⁻¹ - x 3))) *
        ((xτ 0 + x 1)⁻¹ + x 1 * -((x 0 + x 1) ^ 2)⁻¹) - 1) = -(33 / 40) := by
    simp only [D, Duopoly.simulationDuopoly_def, Duopoly.assumptionB_def,
      Duopoly.assumptionA_speed₂, Duopoly.assumptionA_auditProb₂, Duopoly.assumptionA_taxRate,
      x, xτ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three]
    norm_num
  refine ⟨hderiv, h1, h2, by linarith⟩

end Papers.arxiv_2103_02719

end

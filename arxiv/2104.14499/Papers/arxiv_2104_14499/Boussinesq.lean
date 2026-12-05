module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Erdoğan Mehmet Özkan, "On exact solutions of some important nonlinear conformable
time-fractional differential equations", arXiv:2104.14499 (v1),
https://arxiv.org/abs/2104.14499.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.FractionalCalculus.Conformable
public import Papers.arxiv_2104_14499.ExpansionMethod
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Conformable Time-Fractional Boussinesq Equation and Exact Solutions

Formalization of Section 4.1 of Özkan (`arXiv:2104.14499v1`), covering the conformable
time-fractional Boussinesq equation, traveling-wave reductions, algebraic classification into
Sets 1–6, integer real-speed obstructions, and all 16 exact solutions with regular open domains
and non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2104_14499.IsConformableBoussinesqSolOn`,
  `Papers.arxiv_2104_14499.not_isConformableBoussinesqSolOn_sq`,
  `Papers.arxiv_2104_14499.not_isConformableBoussinesqSolOn_step_space`: PDE predicate and
  benchmarks.
* `Papers.arxiv_2104_14499.IsBoussinesqFourthOrderODEOn`,
  `Papers.arxiv_2104_14499.IsBoussinesqReducedODEOn`,
  `Papers.arxiv_2104_14499.isBoussinesqFourthOrderODEOn_of_reducedODE`,
  `Papers.arxiv_2104_14499.exists_affine_integral_of_boussinesqFourthOrderODEOn`,
  `Papers.arxiv_2104_14499.isConformableBoussinesqSolOn_of_fourthOrderODE`,
  `Papers.arxiv_2104_14499.isConformableBoussinesqSolOn_of_reducedODE`: ODE reductions and PDE
  lift.
* `Papers.arxiv_2104_14499.IsBoussinesqAlgSystem`,
  `Papers.arxiv_2104_14499.IsBoussinesqPrintedAlgSystem`,
  `Papers.arxiv_2104_14499.isBoussinesqReducedODEOn_laurentDegTwo`,
  `Papers.arxiv_2104_14499.boussinesq_w1_coeff_discrepancy`,
  `Papers.arxiv_2104_14499.isBoussinesqPrintedAlgSystem_iff_algSystem`: algebraic system and
  equivalence.
* `Papers.arxiv_2104_14499.IsBoussinesqSet1` .. `Papers.arxiv_2104_14499.IsBoussinesqSet6`,
  `Papers.arxiv_2104_14499.isBoussinesqAlgSystem_iff_sets`,
  `Papers.arxiv_2104_14499.boussinesq_no_real_speed_int_*`: classification and integer
  obstructions.
* `Papers.arxiv_2104_14499.boussinesqSol1` .. `Papers.arxiv_2104_14499.boussinesqSol16`, PDE
  proofs, open domain lemmas, and Figure 1 / radicand-constrained non-vacuity and non-constancy
  witnesses.

## Source correspondence

- Paper: Erdoğan Mehmet Özkan, `arXiv:2104.14499v1`, Section 4.1.
- ``: `Papers.arxiv_2104_14499.IsConformableBoussinesqSolOn`, anti-vacuity checks.
- ``–``: `Papers.arxiv_2104_14499.IsBoussinesqFourthOrderODEOn`,
  `Papers.arxiv_2104_14499.IsBoussinesqReducedODEOn`, reduction and twice-integration theorems.
- `` and lines 163–174: `Papers.arxiv_2104_14499.IsBoussinesqAlgSystem`,
  `Papers.arxiv_2104_14499.IsBoussinesqPrintedAlgSystem`,
  `Papers.arxiv_2104_14499.boussinesq_w1_coeff_discrepancy`.
- Sets 1–6 (lines 182–197): `Papers.arxiv_2104_14499.IsBoussinesqSet1` ..
  `Papers.arxiv_2104_14499.IsBoussinesqSet6`,
  `Papers.arxiv_2104_14499.isBoussinesqAlgSystem_iff_sets`.
- Solutions 1–6 (`u₁`–`u₁₆`, lines 204–360) and Figure 1 (lines 363–368):
  `Papers.arxiv_2104_14499.boussinesqSol1` .. `Papers.arxiv_2104_14499.boussinesqSol16`, PDE
  theorems, and witnesses.

## Formalization Notes

1. **Sign discrepancy in the `W^1` coefficient (line 170)**: the printed system has `+ 2 a₁ a₀`
   where expanding `U'' + (k² - 1) U - U²` yields `-2 a₁ a₀` (`boussinesq_w1_coeff_discrepancy`).
   For `λ ≠ 0`, `a₁ = 0` is forced, so both systems share the same solution set
   (`isBoussinesqPrintedAlgSystem_iff_algSystem`).
2. **Real wave speeds for integer `(λ, μ)`**: in Sets 1–3 with `λ μ < 0` (`16 λ μ + 1 < 0`,
   `4 λ μ + 1 < 0`) and Sets 4–6 with `λ μ > 0` (`1 - 4 λ μ < 0`, `1 - 16 λ μ < 0`), no real
   speed `k : ℝ` exists for integer parameters (`boussinesq_no_real_speed_int_*`). Real
   solutions exist for real `(λ, μ)` satisfying radicand nonnegativity, e.g. Figure 1(b).
3. **Typography in `u₁₅` (line 346) and `u₆` alias (line 256)**: `u₁₅` prints an extra inner
   minus inside an even square; `u₆` is labeled `U₃₃`.
4. **Trigonometric sign convention (`λ < 0, μ < 0`)**: inherited from ``,
   `Papers.arxiv_2104_14499.riccatiTrigRatio` agrees with
   `Papers.arxiv_2104_14499.riccatiTrigRatioSigned` on all even powers (`λ μ > 0`).
-/

public section

namespace Papers.arxiv_2104_14499

open Filter Set Topology ODE

/-! ### 1. Conformable Time-Fractional Boussinesq PDE Predicate -/

/-- A function `u : ℝ → ℝ → ℝ` solves the conformable time-fractional Boussinesq PDE of order
`α` on `Ω ⊆ ℝ × ℝ` when every `(x, t) ∈ Ω` has `0 < t`, local order-`2` sequential conformable
differentiability, `C^4` spatial regularity, and `D^{2α}_t u - u_{xx} - (u^2)_{xx} + u_{xxxx} = 0`.
-/
def IsConformableBoussinesqSolOn (α : ℝ) (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, 0 < p.2 ∧ (∀ᶠ s in 𝓝 p.2, ConformableDifferentiableAt α (u p.1) s) ∧
    ConformableDifferentiableAt α (conformableDeriv α (u p.1)) p.2 ∧
    ContDiffAt ℝ 4 (fun y ↦ u y p.2) p.1 ∧
    iteratedConformableDeriv 2 α (u p.1) p.2 - iteratedDeriv 2 (fun y ↦ u y p.2) p.1 -
      iteratedDeriv 2 (fun y ↦ (u y p.2) ^ 2) p.1 + iteratedDeriv 4 (fun y ↦ u y p.2) p.1 = 0

/-- Explicit defining formula for `IsConformableBoussinesqSolOn`. -/
theorem isConformableBoussinesqSolOn_def (α : ℝ) (u : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsConformableBoussinesqSolOn α u Ω = (∀ p ∈ Ω, 0 < p.2 ∧
      (∀ᶠ s in 𝓝 p.2, ConformableDifferentiableAt α (u p.1) s) ∧
      ConformableDifferentiableAt α (conformableDeriv α (u p.1)) p.2 ∧
      ContDiffAt ℝ 4 (fun y ↦ u y p.2) p.1 ∧
      iteratedConformableDeriv 2 α (u p.1) p.2 - iteratedDeriv 2 (fun y ↦ u y p.2) p.1 -
        iteratedDeriv 2 (fun y ↦ (u y p.2) ^ 2) p.1 +
        iteratedDeriv 4 (fun y ↦ u y p.2) p.1 = 0) := by rfl

@[grind =] theorem isConformableBoussinesqSolOn_iff {α : ℝ} {u : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsConformableBoussinesqSolOn α u Ω ↔ ∀ p ∈ Ω, 0 < p.2 ∧
      (∀ᶠ s in 𝓝 p.2, ConformableDifferentiableAt α (u p.1) s) ∧
      ConformableDifferentiableAt α (conformableDeriv α (u p.1)) p.2 ∧
      ContDiffAt ℝ 4 (fun y ↦ u y p.2) p.1 ∧
      iteratedConformableDeriv 2 α (u p.1) p.2 - iteratedDeriv 2 (fun y ↦ u y p.2) p.1 -
        iteratedDeriv 2 (fun y ↦ (u y p.2) ^ 2) p.1 +
        iteratedDeriv 4 (fun y ↦ u y p.2) p.1 = 0 := by rfl

/-- Domain monotonicity for `IsConformableBoussinesqSolOn`. -/
theorem IsConformableBoussinesqSolOn.mono {α : ℝ} {u : ℝ → ℝ → ℝ} {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    (hsub : Ω₁ ⊆ Ω₂) (hu : IsConformableBoussinesqSolOn α u Ω₂) :
    IsConformableBoussinesqSolOn α u Ω₁ := fun p hp ↦ hu p (hsub hp)

/-- Anti-vacuity benchmark: `u(x, t) = x ^ 2` does not solve the conformable Boussinesq PDE on
the upper half-plane `{p : ℝ × ℝ | 0 < p.2}`. -/
theorem not_isConformableBoussinesqSolOn_sq (α : ℝ) :
    ¬ IsConformableBoussinesqSolOn α (fun x (_ : ℝ) ↦ x ^ 2) {p : ℝ × ℝ | 0 < p.2} := by
  intro hsol
  have hp : ((1 : ℝ), (1 : ℝ)) ∈ {p : ℝ × ℝ | 0 < p.2} := by
    simp only [Set.mem_ofPred_eq]; exact zero_lt_one
  obtain ⟨_, _, _, _, heq⟩ := (isConformableBoussinesqSolOn_iff.mp hsol) ((1 : ℝ), (1 : ℝ)) hp
  have h0 : iteratedConformableDeriv 2 α (fun _ : ℝ ↦ ((1 : ℝ) ^ 2)) 1 = 0 := by
    rw [iteratedConformableDeriv_two]
    have h1 : conformableDeriv α (fun _ : ℝ ↦ ((1 : ℝ) ^ 2)) = fun _ : ℝ ↦ (0 : ℝ) := by
      ext s; exact conformableDeriv_const α ((1 : ℝ) ^ 2) s
    rw [h1, conformableDeriv_const]
  have h2 : iteratedDeriv 2 (fun y : ℝ ↦ y ^ 2) 1 = 2 := by simp [Nat.descFactorial]
  have h4sq : iteratedDeriv 2 (fun y : ℝ ↦ (y ^ 2) ^ 2) 1 = 12 := by
    rw [show (fun y : ℝ ↦ (y ^ 2) ^ 2) = fun y : ℝ ↦ y ^ 4 by ext y; ring]
    simp [Nat.descFactorial]
  have h4 : iteratedDeriv 4 (fun y : ℝ ↦ y ^ 2) 1 = 0 := by simp [Nat.descFactorial]
  rw [h0, h2, h4sq, h4] at heq; norm_num at heq

/-- Anti-vacuity benchmark: a spatially discontinuous step function fails the `C^4` spatial
regularity requirement of `IsConformableBoussinesqSolOn` on `{p : ℝ × ℝ | 0 < p.2}`. -/
theorem not_isConformableBoussinesqSolOn_step_space (α : ℝ) :
    ¬ IsConformableBoussinesqSolOn α (fun x (_ : ℝ) ↦ if 0 < x then (1 : ℝ) else 0)
      {p : ℝ × ℝ | 0 < p.2} := by
  intro hsol
  have hp : ((0 : ℝ), (1 : ℝ)) ∈ {p : ℝ × ℝ | 0 < p.2} := by
    simp only [Set.mem_ofPred_eq]; exact zero_lt_one
  obtain ⟨_, _, _, hc4, _⟩ := (isConformableBoussinesqSolOn_iff.mp hsol) ((0 : ℝ), (1 : ℝ)) hp
  have ht0 : Filter.Tendsto (fun y : ℝ ↦ if 0 < y then (1 : ℝ) else 0) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (if (0 : ℝ) < 0 then (1 : ℝ) else 0) = 0 := by simp
    simpa [h0] using hc4.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht1 : Filter.Tendsto (fun y : ℝ ↦ if 0 < y then (1 : ℝ) else 0) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y); simp [hy]
  exact one_ne_zero (tendsto_nhds_unique ht1 ht0)

/-! ### 2. Traveling-Wave ODE Reductions and Twice-Integration -/

/-- Fourth-order traveling-wave ODE `(k^2 - 1) U'' - (U^2)'' + U'''' = 0` on `S ⊆ ℝ`. -/
def IsBoussinesqFourthOrderODEOn (k : ℝ) (U : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ε ∈ S, ContDiffAt ℝ 4 U ε ∧ (k ^ 2 - 1) * iteratedDeriv 2 U ε -
    iteratedDeriv 2 (fun z ↦ (U z) ^ 2) ε + iteratedDeriv 4 U ε = 0

/-- Explicit defining formula for `IsBoussinesqFourthOrderODEOn`. -/
theorem isBoussinesqFourthOrderODEOn_def (k : ℝ) (U : ℝ → ℝ) (S : Set ℝ) :
    IsBoussinesqFourthOrderODEOn k U S = (∀ ε ∈ S, ContDiffAt ℝ 4 U ε ∧
      (k ^ 2 - 1) * iteratedDeriv 2 U ε - iteratedDeriv 2 (fun z ↦ (U z) ^ 2) ε +
        iteratedDeriv 4 U ε = 0) := by rfl

@[grind =] theorem isBoussinesqFourthOrderODEOn_iff {k : ℝ} {U : ℝ → ℝ} {S : Set ℝ} :
    IsBoussinesqFourthOrderODEOn k U S ↔ ∀ ε ∈ S, ContDiffAt ℝ 4 U ε ∧
      (k ^ 2 - 1) * iteratedDeriv 2 U ε - iteratedDeriv 2 (fun z ↦ (U z) ^ 2) ε +
        iteratedDeriv 4 U ε = 0 := by rfl

/-- Integrated second-order traveling-wave ODE `U'' + (k^2 - 1) U - U^2 = 0` on `S ⊆ ℝ`. -/
def IsBoussinesqReducedODEOn (k : ℝ) (U : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ε ∈ S, ContDiffAt ℝ 2 U ε ∧ iteratedDeriv 2 U ε + (k ^ 2 - 1) * U ε - (U ε) ^ 2 = 0

/-- Explicit defining formula for `IsBoussinesqReducedODEOn`. -/
theorem isBoussinesqReducedODEOn_def (k : ℝ) (U : ℝ → ℝ) (S : Set ℝ) :
    IsBoussinesqReducedODEOn k U S =
      (∀ ε ∈ S, ContDiffAt ℝ 2 U ε ∧ iteratedDeriv 2 U ε + (k ^ 2 - 1) * U ε - (U ε) ^ 2 = 0) :=
  by rfl

@[grind =] theorem isBoussinesqReducedODEOn_iff {k : ℝ} {U : ℝ → ℝ} {S : Set ℝ} :
    IsBoussinesqReducedODEOn k U S ↔
      ∀ ε ∈ S, ContDiffAt ℝ 2 U ε ∧ iteratedDeriv 2 U ε + (k ^ 2 - 1) * U ε - (U ε) ^ 2 = 0 :=
  by rfl

private lemma iteratedDeriv_two_iteratedDeriv_two (U : ℝ → ℝ) (ε : ℝ) :
    iteratedDeriv 2 (iteratedDeriv 2 U) ε = iteratedDeriv 4 U ε := by
  simp only [iteratedDeriv_eq_iterate]; change (deriv^[2] (deriv^[2] U)) ε = (deriv^[4] U) ε
  rw [← Function.iterate_add_apply]

/-- Differentiating the reduced second-order ODE `U'' + (k^2 - 1) U - U^2 = 0` twice on an open
set `S` where `U` is `C^4` produces a solution of the fourth-order traveling-wave ODE. -/
theorem isBoussinesqFourthOrderODEOn_of_reducedODE {k : ℝ} {U : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hC4 : ContDiffOn ℝ 4 U S) (hred : IsBoussinesqReducedODEOn k U S) :
    IsBoussinesqFourthOrderODEOn k U S := by
  rw [isBoussinesqFourthOrderODEOn_iff]; intro ε hε
  have hU4 : ContDiffAt ℝ 4 U ε := hC4.contDiffAt (hS.mem_nhds hε)
  refine ⟨hU4, ?_⟩
  have hev : iteratedDeriv 2 U =ᶠ[𝓝 ε] fun z ↦ (U z) ^ 2 - (k ^ 2 - 1) * U z := by
    filter_upwards [hS.mem_nhds hε] with z hz
    have hrz := (isBoussinesqReducedODEOn_iff.mp hred z hz).2; linarith
  have h_eq := hev.iteratedDeriv_eq 2; rw [iteratedDeriv_two_iteratedDeriv_two] at h_eq
  have hU2 : ContDiffAt ℝ 2 U ε := hU4.of_le (by norm_num)
  have hsub : iteratedDeriv 2 (fun z ↦ (U z) ^ 2 - (k ^ 2 - 1) * U z) ε =
      iteratedDeriv 2 (fun z ↦ (U z) ^ 2) ε - (k ^ 2 - 1) * iteratedDeriv 2 U ε := by
    have hmul : ContDiffAt ℝ 2 (fun z ↦ (k ^ 2 - 1) * U z) ε := contDiffAt_const.mul hU2
    have hsub' := iteratedDeriv_fun_sub (hU2.pow 2) hmul
    rw [iteratedDeriv_const_mul_field (k ^ 2 - 1) U] at hsub'; exact hsub'
  rw [h_eq, hsub]; ring

/-- Twice-integration on a preconnected open interval `S`: every `C^4` solution to the
fourth-order traveling-wave ODE `(k^2 - 1) U'' - (U^2)'' + U'''' = 0` satisfies
`U'' + (k^2 - 1) U - U^2 = c₁ * ε + c₂` for constants `c₁, c₂ : ℝ`. -/
theorem exists_affine_integral_of_boussinesqFourthOrderODEOn {k : ℝ} {U : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hconn : IsPreconnected S)
    (hode : IsBoussinesqFourthOrderODEOn k U S) :
    ∃ c₁ c₂ : ℝ, ∀ ε ∈ S, iteratedDeriv 2 U ε + (k ^ 2 - 1) * U ε - (U ε) ^ 2 = c₁ * ε + c₂ := by
  let G : ℝ → ℝ := fun z ↦ iteratedDeriv 2 U z + (k ^ 2 - 1) * U z - (U z) ^ 2
  have hC4 : ∀ z ∈ S, ContDiffAt ℝ 4 U z :=
    fun z hz ↦ (isBoussinesqFourthOrderODEOn_iff.mp hode z hz).1
  have hU3 : ∀ z ∈ S, ContDiffAt ℝ 2 (iteratedDeriv 2 U) z := fun z hz ↦ by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      ((hC4 z hz).derivWithin (m := 3) (by norm_num)).derivWithin (m := 2) (by norm_num)
  have hG2 : ∀ z ∈ S, ContDiffAt ℝ 2 G z := fun z hz ↦
    ((hU3 z hz).add (contDiffAt_const.mul ((hC4 z hz).of_le (by norm_num)))).sub
      (((hC4 z hz).of_le (by norm_num)).pow 2)
  have hderivG_diff : DifferentiableOn ℝ (deriv G) S := fun z hz ↦
    (((hG2 z hz).derivWithin (by norm_num)).differentiableAt one_ne_zero).differentiableWithinAt
  have hG_diff : DifferentiableOn ℝ G S := fun z hz ↦
    ((hG2 z hz).differentiableAt (by norm_num)).differentiableWithinAt
  have hderiv2G_eq_zero : Set.EqOn (deriv (deriv G)) 0 S := by
    intro z hz
    have hUz2 : ContDiffAt ℝ 2 U z := (hC4 z hz).of_le (by norm_num)
    have hmul : ContDiffAt ℝ 2 (fun w ↦ (k ^ 2 - 1) * U w) z := contDiffAt_const.mul hUz2
    have hG2d : deriv (deriv G) z = iteratedDeriv 2 G z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h1 := iteratedDeriv_fun_sub ((hU3 z hz).add hmul) (hUz2.pow 2)
    have h2 := iteratedDeriv_fun_add (hU3 z hz) hmul
    rw [iteratedDeriv_const_mul_field (k ^ 2 - 1) U] at h2
    have hadd_sub : deriv (deriv G) z = iteratedDeriv 2 (iteratedDeriv 2 U) z +
        (k ^ 2 - 1) * iteratedDeriv 2 U z - iteratedDeriv 2 (fun w ↦ (U w) ^ 2) z := by
      rw [hG2d]; change iteratedDeriv 2 (fun i ↦ iteratedDeriv 2 U i + (k ^ 2 - 1) * U i -
        U i ^ 2) z = _; rw [h1, h2]
    rw [hadd_sub, iteratedDeriv_two_iteratedDeriv_two]
    have hode_z := (isBoussinesqFourthOrderODEOn_iff.mp hode z hz).2
    simpa [Pi.zero_apply] using by linarith
  obtain ⟨c₁, hc₁⟩ := hS.exists_is_const_of_deriv_eq_zero hconn hderivG_diff hderiv2G_eq_zero
  have hlin_diff : DifferentiableOn ℝ (fun z ↦ G z - c₁ * z) S :=
    hG_diff.sub ((differentiable_id.const_mul c₁).differentiableOn)
  have hlin_deriv_zero : Set.EqOn (deriv (fun z ↦ G z - c₁ * z)) 0 S := by
    intro z hz
    have hGz : DifferentiableAt ℝ G z := (hG2 z hz).differentiableAt (by norm_num)
    have hcz : HasDerivAt (fun w : ℝ ↦ c₁ * w) c₁ z := by
      simpa using (hasDerivAt_id z).const_mul c₁
    rw [(hGz.hasDerivAt.fun_sub hcz).deriv, hc₁ z hz, sub_self, Pi.zero_apply]
  obtain ⟨c₂, hc₂⟩ := hS.exists_is_const_of_deriv_eq_zero hconn hlin_diff hlin_deriv_zero
  refine ⟨c₁, c₂, fun z hz ↦ ?_⟩
  have hval := hc₂ z hz; dsimp [G] at hval ⊢; linarith

/-- Lifting a fourth-order traveling-wave ODE solution to a classical solution of the conformable
time-fractional Boussinesq PDE via `conformableWaveCoord k α x t`. -/
theorem isConformableBoussinesqSolOn_of_fourthOrderODE {α k : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {U : ℝ → ℝ} {S : Set ℝ} (hode : IsBoussinesqFourthOrderODEOn k U S) :
    IsConformableBoussinesqSolOn α (fun x t ↦ U (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ conformableWaveCoord k α p.1 p.2 ∈ S} := by
  rw [isConformableBoussinesqSolOn_iff]; rintro ⟨x, t⟩ ⟨ht, hξ⟩
  have hα0 : α ≠ 0 := hα.1.ne'
  obtain ⟨hU4, hode_ξ⟩ := isBoussinesqFourthOrderODEOn_iff.mp hode (conformableWaveCoord k α x t) hξ
  have hU2 : ContDiffAt ℝ 2 U (conformableWaveCoord k α x t) := hU4.of_le (by norm_num)
  refine ⟨ht, eventually_conformableDifferentiableAt_comp_conformableWaveCoord hα0 ht hU2,
    conformableDifferentiableAt_conformableDeriv_comp_conformableWaveCoord hα0 ht hU2,
    contDiffAt_comp_conformableWaveCoord_space hU4, ?_⟩
  rw [iteratedConformableDeriv_two_comp_conformableWaveCoord hα0 ht hU2,
    iteratedDeriv_comp_conformableWaveCoord_space 2 k α t U x,
    iteratedDeriv_comp_conformableWaveCoord_space 4 k α t U x]
  have hsq_eq : (fun y ↦ (U (conformableWaveCoord k α y t)) ^ 2) =
      fun y ↦ ((fun z ↦ (U z) ^ 2) (conformableWaveCoord k α y t)) := by rfl
  rw [hsq_eq, iteratedDeriv_comp_conformableWaveCoord_space 2 k α t (fun z ↦ (U z) ^ 2) x]
  linarith

/-- Lifting a `C^4` reduced second-order traveling-wave ODE solution on an open set `S` to a
classical solution of the conformable time-fractional Boussinesq PDE. -/
theorem isConformableBoussinesqSolOn_of_reducedODE {α k : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {U : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hC4 : ContDiffOn ℝ 4 U S)
    (hred : IsBoussinesqReducedODEOn k U S) :
    IsConformableBoussinesqSolOn α (fun x t ↦ U (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ conformableWaveCoord k α p.1 p.2 ∈ S} :=
  isConformableBoussinesqSolOn_of_fourthOrderODE hα
    (isBoussinesqFourthOrderODEOn_of_reducedODE hS hC4 hred)

/-! ### 3. Algebraic System, Sign Discrepancy, and Classification of Sets 1–6 -/

/-- Exact 9-equation algebraic system obtained by substituting the degree-two Laurent ansatz into
`U'' + (k^2 - 1) U - U^2 = 0` along `w' = μ + λ w^2`. -/
def IsBoussinesqAlgSystem (lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ) : Prop :=
  6 * mu ^ 2 * b₂ - b₂ ^ 2 = 0 ∧
  2 * mu ^ 2 * b₁ - 2 * b₁ * b₂ = 0 ∧
  8 * mu * lam * b₂ + (k ^ 2 - 1) * b₂ - b₁ ^ 2 - 2 * b₂ * a₀ = 0 ∧
  2 * mu * lam * b₁ + (k ^ 2 - 1) * b₁ - 2 * b₂ * a₁ - 2 * b₁ * a₀ = 0 ∧
  2 * lam ^ 2 * b₂ + 2 * mu ^ 2 * a₂ + (k ^ 2 - 1) * a₀ - a₀ ^ 2 - 2 * b₂ * a₂ -
    2 * b₁ * a₁ = 0 ∧
  2 * mu * lam * a₁ + (k ^ 2 - 1) * a₁ - 2 * b₁ * a₂ - 2 * a₁ * a₀ = 0 ∧
  8 * mu * lam * a₂ + (k ^ 2 - 1) * a₂ - a₁ ^ 2 - 2 * a₂ * a₀ = 0 ∧
  2 * lam ^ 2 * a₁ - 2 * a₁ * a₂ = 0 ∧
  6 * lam ^ 2 * a₂ - a₂ ^ 2 = 0

/-- Explicit defining formula for `IsBoussinesqAlgSystem`. -/
theorem isBoussinesqAlgSystem_def (lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ) :
    IsBoussinesqAlgSystem lam mu k a₀ a₁ a₂ b₁ b₂ =
      (6 * mu ^ 2 * b₂ - b₂ ^ 2 = 0 ∧ 2 * mu ^ 2 * b₁ - 2 * b₁ * b₂ = 0 ∧
      8 * mu * lam * b₂ + (k ^ 2 - 1) * b₂ - b₁ ^ 2 - 2 * b₂ * a₀ = 0 ∧
      2 * mu * lam * b₁ + (k ^ 2 - 1) * b₁ - 2 * b₂ * a₁ - 2 * b₁ * a₀ = 0 ∧
      2 * lam ^ 2 * b₂ + 2 * mu ^ 2 * a₂ + (k ^ 2 - 1) * a₀ - a₀ ^ 2 - 2 * b₂ * a₂ -
        2 * b₁ * a₁ = 0 ∧
      2 * mu * lam * a₁ + (k ^ 2 - 1) * a₁ - 2 * b₁ * a₂ - 2 * a₁ * a₀ = 0 ∧
      8 * mu * lam * a₂ + (k ^ 2 - 1) * a₂ - a₁ ^ 2 - 2 * a₂ * a₀ = 0 ∧
      2 * lam ^ 2 * a₁ - 2 * a₁ * a₂ = 0 ∧ 6 * lam ^ 2 * a₂ - a₂ ^ 2 = 0) := by rfl

/-- Equational characterization of `IsBoussinesqAlgSystem`. -/
@[grind =] theorem isBoussinesqAlgSystem_iff {lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} :
    IsBoussinesqAlgSystem lam mu k a₀ a₁ a₂ b₁ b₂ ↔
      6 * mu ^ 2 * b₂ - b₂ ^ 2 = 0 ∧ 2 * mu ^ 2 * b₁ - 2 * b₁ * b₂ = 0 ∧
      8 * mu * lam * b₂ + (k ^ 2 - 1) * b₂ - b₁ ^ 2 - 2 * b₂ * a₀ = 0 ∧
      2 * mu * lam * b₁ + (k ^ 2 - 1) * b₁ - 2 * b₂ * a₁ - 2 * b₁ * a₀ = 0 ∧
      2 * lam ^ 2 * b₂ + 2 * mu ^ 2 * a₂ + (k ^ 2 - 1) * a₀ - a₀ ^ 2 - 2 * b₂ * a₂ -
        2 * b₁ * a₁ = 0 ∧
      2 * mu * lam * a₁ + (k ^ 2 - 1) * a₁ - 2 * b₁ * a₂ - 2 * a₁ * a₀ = 0 ∧
      8 * mu * lam * a₂ + (k ^ 2 - 1) * a₂ - a₁ ^ 2 - 2 * a₂ * a₀ = 0 ∧
      2 * lam ^ 2 * a₁ - 2 * a₁ * a₂ = 0 ∧ 6 * lam ^ 2 * a₂ - a₂ ^ 2 = 0 := by rfl

/-- Printed 9-equation algebraic system with `+ 2 * a₁ * a₀` in the `W^1` equation. -/
def IsBoussinesqPrintedAlgSystem (lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ) : Prop :=
  6 * mu ^ 2 * b₂ - b₂ ^ 2 = 0 ∧ 2 * mu ^ 2 * b₁ - 2 * b₁ * b₂ = 0 ∧
  8 * mu * lam * b₂ + (k ^ 2 - 1) * b₂ - b₁ ^ 2 - 2 * b₂ * a₀ = 0 ∧
  2 * mu * lam * b₁ + (k ^ 2 - 1) * b₁ - 2 * b₂ * a₁ - 2 * b₁ * a₀ = 0 ∧
  2 * lam ^ 2 * b₂ + 2 * mu ^ 2 * a₂ + (k ^ 2 - 1) * a₀ - a₀ ^ 2 - 2 * b₂ * a₂ - 2 * b₁ * a₁ = 0 ∧
  2 * mu * lam * a₁ + (k ^ 2 - 1) * a₁ - 2 * b₁ * a₂ + 2 * a₁ * a₀ = 0 ∧
  8 * mu * lam * a₂ + (k ^ 2 - 1) * a₂ - a₁ ^ 2 - 2 * a₂ * a₀ = 0 ∧
  2 * lam ^ 2 * a₁ - 2 * a₁ * a₂ = 0 ∧ 6 * lam ^ 2 * a₂ - a₂ ^ 2 = 0

/-- Explicit defining formula for `IsBoussinesqPrintedAlgSystem`. -/
theorem isBoussinesqPrintedAlgSystem_def (lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ) :
    IsBoussinesqPrintedAlgSystem lam mu k a₀ a₁ a₂ b₁ b₂ =
      (6 * mu ^ 2 * b₂ - b₂ ^ 2 = 0 ∧ 2 * mu ^ 2 * b₁ - 2 * b₁ * b₂ = 0 ∧
      8 * mu * lam * b₂ + (k ^ 2 - 1) * b₂ - b₁ ^ 2 - 2 * b₂ * a₀ = 0 ∧
      2 * mu * lam * b₁ + (k ^ 2 - 1) * b₁ - 2 * b₂ * a₁ - 2 * b₁ * a₀ = 0 ∧
      2 * lam ^ 2 * b₂ + 2 * mu ^ 2 * a₂ + (k ^ 2 - 1) * a₀ - a₀ ^ 2 - 2 * b₂ * a₂ -
        2 * b₁ * a₁ = 0 ∧
      2 * mu * lam * a₁ + (k ^ 2 - 1) * a₁ - 2 * b₁ * a₂ + 2 * a₁ * a₀ = 0 ∧
      8 * mu * lam * a₂ + (k ^ 2 - 1) * a₂ - a₁ ^ 2 - 2 * a₂ * a₀ = 0 ∧
      2 * lam ^ 2 * a₁ - 2 * a₁ * a₂ = 0 ∧ 6 * lam ^ 2 * a₂ - a₂ ^ 2 = 0) := by rfl

/-- Equational characterization of `IsBoussinesqPrintedAlgSystem`. -/
@[grind =] theorem isBoussinesqPrintedAlgSystem_iff {lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} :
    IsBoussinesqPrintedAlgSystem lam mu k a₀ a₁ a₂ b₁ b₂ ↔
      6 * mu ^ 2 * b₂ - b₂ ^ 2 = 0 ∧ 2 * mu ^ 2 * b₁ - 2 * b₁ * b₂ = 0 ∧
      8 * mu * lam * b₂ + (k ^ 2 - 1) * b₂ - b₁ ^ 2 - 2 * b₂ * a₀ = 0 ∧
      2 * mu * lam * b₁ + (k ^ 2 - 1) * b₁ - 2 * b₂ * a₁ - 2 * b₁ * a₀ = 0 ∧
      2 * lam ^ 2 * b₂ + 2 * mu ^ 2 * a₂ + (k ^ 2 - 1) * a₀ - a₀ ^ 2 - 2 * b₂ * a₂ -
        2 * b₁ * a₁ = 0 ∧
      2 * mu * lam * a₁ + (k ^ 2 - 1) * a₁ - 2 * b₁ * a₂ + 2 * a₁ * a₀ = 0 ∧
      8 * mu * lam * a₂ + (k ^ 2 - 1) * a₂ - a₁ ^ 2 - 2 * a₂ * a₀ = 0 ∧
      2 * lam ^ 2 * a₁ - 2 * a₁ * a₂ = 0 ∧ 6 * lam ^ 2 * a₂ - a₂ ^ 2 = 0 := by rfl

/-- **Master Laurent substitution theorem**: if `w` solves `w' = μ + λ w^2` on an open set `S`,
either `b₁ = b₂ = 0` or `w` is nonvanishing on `S`, and `(lam, mu, k, a₀, a₁, a₂, b₁, b₂)` solves
`IsBoussinesqAlgSystem`, then `Papers.arxiv_2104_14499.laurentDegTwo a₀ a₁ a₂ b₁ b₂ w` is `C^4`
on `S` and solves `IsBoussinesqReducedODEOn k _ S`. -/
theorem isBoussinesqReducedODEOn_laurentDegTwo {lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ}
    {w : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hw : IsRiccatiSolOn (fun _ ↦ mu) 0 (fun _ ↦ lam) w S)
    (hb : (b₁ = 0 ∧ b₂ = 0) ∨ ∀ ε ∈ S, w ε ≠ 0)
    (halg : IsBoussinesqAlgSystem lam mu k a₀ a₁ a₂ b₁ b₂) :
    ContDiffOn ℝ 4 (laurentDegTwo a₀ a₁ a₂ b₁ b₂ w) S ∧
      IsBoussinesqReducedODEOn k (laurentDegTwo a₀ a₁ a₂ b₁ b₂ w) S := by
  obtain ⟨e4n, e3n, e2n, e1n, e0, e1p, e2p, e3p, e4p⟩ := isBoussinesqAlgSystem_iff.mp halg
  have hC4 : ContDiffOn ℝ 4 (laurentDegTwo a₀ a₁ a₂ b₁ b₂ w) S := by
    rw [hS.contDiffOn_iff]; intro ε hε
    exact (contDiffAt_laurentDegTwo hS hw hε (hb.imp id (fun h ↦ h ε hε))).of_le le_top
  refine ⟨hC4, ?_⟩
  rw [isBoussinesqReducedODEOn_iff]; intro ε hε
  have hbε : (b₁ = 0 ∧ b₂ = 0) ∨ w ε ≠ 0 := hb.imp id (fun h ↦ h ε hε)
  refine ⟨(hC4.contDiffAt (hS.mem_nhds hε)).of_le (by norm_num), ?_⟩
  have hd2 := iteratedDeriv_two_laurentDegTwo (a₀ := a₀) (a₁ := a₁) (a₂ := a₂)
    (b₁ := b₁) (b₂ := b₂) hS hw hε hbε
  rcases hbε with ⟨rfl, rfl⟩ | hw0
  · rw [hd2, sq_laurentDegTwo_of_b_zero, laurentDegTwo_apply]
    simp only [mul_zero, zero_mul, add_zero, sub_zero] at e0 e1p e2p e3p e4p ⊢
    linear_combination e0 + w ε * e1p + w ε ^ 2 * e2p + w ε ^ 3 * e3p + w ε ^ 4 * e4p
  · rw [hd2, sq_laurentDegTwo hw0, laurentDegTwo_apply]
    linear_combination ((w ε) ^ 4)⁻¹ * e4n + ((w ε) ^ 3)⁻¹ * e3n + ((w ε) ^ 2)⁻¹ * e2n +
      (w ε)⁻¹ * e1n + e0 + w ε * e1p + w ε ^ 2 * e2p + w ε ^ 3 * e3p + w ε ^ 4 * e4p

/-- Concrete witness for the line 170 `W^1` coefficient sign discrepancy: at
`(lam, mu, k, a₀, a₁, a₂, b₁, b₂) = (1, 0, 1, 1, 1, 0, 0, 0)`, the true `W^1` coefficient equals
`-2` whereas the printed expression equals `2`, and evaluating `U(ε) = 1 - 1/ε` at `ε = 1` gives
`U'' + (k^2 - 1) U - U^2 = -2 = (-2) * w(1)` (whereas the printed `+2 * w(1)` gives `2`). -/
theorem boussinesq_w1_coeff_discrepancy :
    let w := riccatiRatRatio 1 1 0; let U := laurentDegTwo 1 1 0 0 0 w
    2 * (0 : ℝ) * 1 * 1 + (1 ^ 2 - 1) * 1 - 2 * 0 * 0 - 2 * 1 * 1 = -2 ∧
    2 * (0 : ℝ) * 1 * 1 + (1 ^ 2 - 1) * 1 - 2 * 0 * 0 + 2 * 1 * 1 = 2 ∧
    iteratedDeriv 2 U 1 + ((1 : ℝ) ^ 2 - 1) * U 1 - (U 1) ^ 2 = -2 ∧
    (2 * (0 : ℝ) * 1 * 1 + (1 ^ 2 - 1) * 1 - 2 * 0 * 0 + 2 * 1 * 1) * w 1 ≠
      (2 * (0 : ℝ) * 1 * 1 + (1 ^ 2 - 1) * 1 - 2 * 0 * 0 - 2 * 1 * 1) * w 1 := by
  dsimp only
  have hw : IsRiccatiSolOn (fun _ ↦ 0) 0 (fun _ ↦ 1) (riccatiRatRatio 1 1 0) (Set.Ioi 0) :=
    (isRiccatiSolOn_riccatiRatRatio one_ne_zero 1 0).mono fun ε (hε : 0 < ε) ↦ by
      simpa using hε.ne'
  have hd2 := iteratedDeriv_two_laurentDegTwo (mu := 0) (lam := 1) (a₀ := 1) (a₁ := 1) (a₂ := 0)
    (b₁ := 0) (b₂ := 0) isOpen_Ioi hw (Set.mem_Ioi.mpr zero_lt_one) (Or.inl ⟨rfl, rfl⟩)
  have hw1 : riccatiRatRatio 1 1 0 1 = -1 := by simp [riccatiRatRatio_apply]
  have hU1 : laurentDegTwo 1 1 0 0 0 (riccatiRatRatio 1 1 0) 1 = 0 := by
    simp [laurentDegTwo_apply]
  have hd2_val : iteratedDeriv 2 (laurentDegTwo 1 1 0 0 0 (riccatiRatRatio 1 1 0)) 1 = -2 := by
    rw [hd2, hw1]; norm_num
  have h1 : 2 * (0 : ℝ) * 1 * 1 + (1 ^ 2 - 1) * 1 - 2 * 0 * 0 - 2 * 1 * 1 = -2 := by norm_num
  have h2 : 2 * (0 : ℝ) * 1 * 1 + (1 ^ 2 - 1) * 1 - 2 * 0 * 0 + 2 * 1 * 1 = 2 := by norm_num
  have h3 : iteratedDeriv 2 (laurentDegTwo 1 1 0 0 0 (riccatiRatRatio 1 1 0)) 1 +
      ((1 : ℝ) ^ 2 - 1) * laurentDegTwo 1 1 0 0 0 (riccatiRatRatio 1 1 0) 1 -
      (laurentDegTwo 1 1 0 0 0 (riccatiRatRatio 1 1 0) 1) ^ 2 = -2 := by
    rw [hd2_val, hU1]; norm_num
  have h4 : (2 * (0 : ℝ) * 1 * 1 + (1 ^ 2 - 1) * 1 - 2 * 0 * 0 + 2 * 1 * 1) *
      riccatiRatRatio 1 1 0 1 ≠
      (2 * (0 : ℝ) * 1 * 1 + (1 ^ 2 - 1) * 1 - 2 * 0 * 0 - 2 * 1 * 1) *
      riccatiRatRatio 1 1 0 1 := by rw [hw1]; norm_num
  exact ⟨h1, h2, h3, h4⟩

/-- Zero-locus equivalence: whenever `lam ≠ 0`, the printed algebraic system with `+ 2 * a₁ * a₀`
is equivalent to `IsBoussinesqAlgSystem` because the `W^4` and `W^3` equations force `a₁ = 0`. -/
theorem isBoussinesqPrintedAlgSystem_iff_algSystem {lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} (hlam : lam ≠ 0) :
    IsBoussinesqPrintedAlgSystem lam mu k a₀ a₁ a₂ b₁ b₂ ↔
      IsBoussinesqAlgSystem lam mu k a₀ a₁ a₂ b₁ b₂ := by
  have ha₁_zero : ∀ a₁' a₂' : ℝ,
      2 * lam ^ 2 * a₁' - 2 * a₁' * a₂' = 0 → 6 * lam ^ 2 * a₂' - a₂' ^ 2 = 0 → a₁' = 0 := by
    intro a₁' a₂' h3 h4
    have ha₂_cases : a₂' = 0 ∨ a₂' = 6 * lam ^ 2 := by
      rcases mul_eq_zero.mp (by linarith : a₂' * (6 * lam ^ 2 - a₂') = 0) with rfl | hsub
      · exact Or.inl rfl
      · exact Or.inr (by linarith)
    rcases ha₂_cases with rfl | rfl
    · exact (mul_eq_zero.mp (by linarith : 2 * lam ^ 2 * a₁' = 0)).resolve_left
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hlam))
    · exact (mul_eq_zero.mp (by linarith : (-10 * lam ^ 2) * a₁' = 0)).resolve_left
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hlam))
  constructor
  · intro hp
    rcases isBoussinesqPrintedAlgSystem_iff.mp hp with ⟨e4n, e3n, e2n, e1n, e0, e1p, e2p, e3p, e4p⟩
    have ha1 := ha₁_zero a₁ a₂ e3p e4p; rw [isBoussinesqAlgSystem_iff]
    refine ⟨e4n, e3n, e2n, e1n, e0, ?_, e2p, e3p, e4p⟩; subst ha1; simpa using e1p
  · intro ha
    rcases isBoussinesqAlgSystem_iff.mp ha with ⟨e4n, e3n, e2n, e1n, e0, e1p, e2p, e3p, e4p⟩
    have ha1 := ha₁_zero a₁ a₂ e3p e4p; rw [isBoussinesqPrintedAlgSystem_iff]
    refine ⟨e4n, e3n, e2n, e1n, e0, ?_, e2p, e3p, e4p⟩; subst ha1; simpa using e1p

/-- Algebraic family **Set 1**: `k^2 = 16 λ μ + 1`, `a₀ = 12 λ μ`, `a₁ = b₁ = 0`,
`a₂ = 6 λ^2`, `b₂ = 6 μ^2`. -/
def IsBoussinesqSet1 (lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ) : Prop :=
  k ^ 2 = 16 * lam * mu + 1 ∧ a₀ = 12 * lam * mu ∧ a₁ = 0 ∧ b₁ = 0 ∧
    a₂ = 6 * lam ^ 2 ∧ b₂ = 6 * mu ^ 2
/-- Algebraic family **Set 2**: `k^2 = 4 λ μ + 1`, `a₀ = 6 λ μ`, `a₁ = b₁ = b₂ = 0`,
`a₂ = 6 λ^2`. -/
def IsBoussinesqSet2 (lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ) : Prop :=
  k ^ 2 = 4 * lam * mu + 1 ∧ a₀ = 6 * lam * mu ∧ a₁ = 0 ∧ b₁ = 0 ∧
    b₂ = 0 ∧ a₂ = 6 * lam ^ 2
/-- Algebraic family **Set 3**: `k^2 = 4 λ μ + 1`, `a₀ = 6 λ μ`, `a₁ = b₁ = a₂ = 0`,
`b₂ = 6 μ^2`. -/
def IsBoussinesqSet3 (lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ) : Prop :=
  k ^ 2 = 4 * lam * mu + 1 ∧ a₀ = 6 * lam * mu ∧ a₁ = 0 ∧ b₁ = 0 ∧
    a₂ = 0 ∧ b₂ = 6 * mu ^ 2
/-- Algebraic family **Set 4**: `k^2 = 1 - 4 λ μ`, `a₀ = 2 λ μ`, `a₁ = b₁ = b₂ = 0`,
`a₂ = 6 λ^2`. -/
def IsBoussinesqSet4 (lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ) : Prop :=
  k ^ 2 = 1 - 4 * lam * mu ∧ a₀ = 2 * lam * mu ∧ a₁ = 0 ∧ b₁ = 0 ∧
    b₂ = 0 ∧ a₂ = 6 * lam ^ 2
/-- Algebraic family **Set 5**: `k^2 = 1 - 4 λ μ`, `a₀ = 2 λ μ`, `a₁ = b₁ = a₂ = 0`,
`b₂ = 6 μ^2`. -/
def IsBoussinesqSet5 (lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ) : Prop :=
  k ^ 2 = 1 - 4 * lam * mu ∧ a₀ = 2 * lam * mu ∧ a₁ = 0 ∧ b₁ = 0 ∧
    a₂ = 0 ∧ b₂ = 6 * mu ^ 2
/-- Algebraic family **Set 6**: `k^2 = 1 - 16 λ μ`, `a₀ = -4 λ μ`, `a₁ = b₁ = 0`,
`a₂ = 6 λ^2`, `b₂ = 6 μ^2`. -/
def IsBoussinesqSet6 (lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ) : Prop :=
  k ^ 2 = 1 - 16 * lam * mu ∧ a₀ = -4 * lam * mu ∧ a₁ = 0 ∧ b₁ = 0 ∧
    a₂ = 6 * lam ^ 2 ∧ b₂ = 6 * mu ^ 2

@[grind =] theorem isBoussinesqSet1_iff {lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} :
    IsBoussinesqSet1 lam mu k a₀ a₁ a₂ b₁ b₂ ↔
      k ^ 2 = 16 * lam * mu + 1 ∧ a₀ = 12 * lam * mu ∧ a₁ = 0 ∧ b₁ = 0 ∧
        a₂ = 6 * lam ^ 2 ∧ b₂ = 6 * mu ^ 2 := by rfl
@[grind =] theorem isBoussinesqSet2_iff {lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} :
    IsBoussinesqSet2 lam mu k a₀ a₁ a₂ b₁ b₂ ↔
      k ^ 2 = 4 * lam * mu + 1 ∧ a₀ = 6 * lam * mu ∧ a₁ = 0 ∧ b₁ = 0 ∧
        b₂ = 0 ∧ a₂ = 6 * lam ^ 2 := by rfl
@[grind =] theorem isBoussinesqSet3_iff {lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} :
    IsBoussinesqSet3 lam mu k a₀ a₁ a₂ b₁ b₂ ↔
      k ^ 2 = 4 * lam * mu + 1 ∧ a₀ = 6 * lam * mu ∧ a₁ = 0 ∧ b₁ = 0 ∧
        a₂ = 0 ∧ b₂ = 6 * mu ^ 2 := by rfl
@[grind =] theorem isBoussinesqSet4_iff {lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} :
    IsBoussinesqSet4 lam mu k a₀ a₁ a₂ b₁ b₂ ↔
      k ^ 2 = 1 - 4 * lam * mu ∧ a₀ = 2 * lam * mu ∧ a₁ = 0 ∧ b₁ = 0 ∧
        b₂ = 0 ∧ a₂ = 6 * lam ^ 2 := by rfl
@[grind =] theorem isBoussinesqSet5_iff {lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} :
    IsBoussinesqSet5 lam mu k a₀ a₁ a₂ b₁ b₂ ↔
      k ^ 2 = 1 - 4 * lam * mu ∧ a₀ = 2 * lam * mu ∧ a₁ = 0 ∧ b₁ = 0 ∧
        a₂ = 0 ∧ b₂ = 6 * mu ^ 2 := by rfl
@[grind =] theorem isBoussinesqSet6_iff {lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} :
    IsBoussinesqSet6 lam mu k a₀ a₁ a₂ b₁ b₂ ↔
      k ^ 2 = 1 - 16 * lam * mu ∧ a₀ = -4 * lam * mu ∧ a₁ = 0 ∧ b₁ = 0 ∧
        a₂ = 6 * lam ^ 2 ∧ b₂ = 6 * mu ^ 2 := by rfl

private theorem sq_eq_iff_eq_neg_sqrt_or_sqrt {k r : ℝ} (hr : 0 ≤ r) :
    k ^ 2 = r ↔ k = -Real.sqrt r ∨ k = Real.sqrt r := by
  refine ⟨fun hk ↦ ?_, ?_⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hk.trans (Real.sq_sqrt hr).symm) with h | h
    · exact Or.inr h
    · exact Or.inl h
  · rintro (rfl | rfl) <;> simp [Real.sq_sqrt hr]

/-- Companion square-root wave-speed characterization for `IsBoussinesqSet1`. -/
theorem isBoussinesqSet1_sqrt_iff {lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} (hr : 0 ≤ 16 * lam * mu + 1) :
    IsBoussinesqSet1 lam mu k a₀ a₁ a₂ b₁ b₂ ↔
      (k = -Real.sqrt (16 * lam * mu + 1) ∨ k = Real.sqrt (16 * lam * mu + 1)) ∧
        a₀ = 12 * lam * mu ∧ a₁ = 0 ∧ b₁ = 0 ∧ a₂ = 6 * lam ^ 2 ∧ b₂ = 6 * mu ^ 2 := by
  simp only [isBoussinesqSet1_iff, sq_eq_iff_eq_neg_sqrt_or_sqrt hr]
/-- Companion square-root wave-speed characterization for `IsBoussinesqSet2`. -/
theorem isBoussinesqSet2_sqrt_iff {lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} (hr : 0 ≤ 4 * lam * mu + 1) :
    IsBoussinesqSet2 lam mu k a₀ a₁ a₂ b₁ b₂ ↔
      (k = -Real.sqrt (4 * lam * mu + 1) ∨ k = Real.sqrt (4 * lam * mu + 1)) ∧
        a₀ = 6 * lam * mu ∧ a₁ = 0 ∧ b₁ = 0 ∧ b₂ = 0 ∧ a₂ = 6 * lam ^ 2 := by
  simp only [isBoussinesqSet2_iff, sq_eq_iff_eq_neg_sqrt_or_sqrt hr]
/-- Companion square-root wave-speed characterization for `IsBoussinesqSet3`. -/
theorem isBoussinesqSet3_sqrt_iff {lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} (hr : 0 ≤ 4 * lam * mu + 1) :
    IsBoussinesqSet3 lam mu k a₀ a₁ a₂ b₁ b₂ ↔
      (k = -Real.sqrt (4 * lam * mu + 1) ∨ k = Real.sqrt (4 * lam * mu + 1)) ∧
        a₀ = 6 * lam * mu ∧ a₁ = 0 ∧ b₁ = 0 ∧ a₂ = 0 ∧ b₂ = 6 * mu ^ 2 := by
  simp only [isBoussinesqSet3_iff, sq_eq_iff_eq_neg_sqrt_or_sqrt hr]
/-- Companion square-root wave-speed characterization for `IsBoussinesqSet4`. -/
theorem isBoussinesqSet4_sqrt_iff {lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} (hr : 0 ≤ 1 - 4 * lam * mu) :
    IsBoussinesqSet4 lam mu k a₀ a₁ a₂ b₁ b₂ ↔
      (k = -Real.sqrt (1 - 4 * lam * mu) ∨ k = Real.sqrt (1 - 4 * lam * mu)) ∧
        a₀ = 2 * lam * mu ∧ a₁ = 0 ∧ b₁ = 0 ∧ b₂ = 0 ∧ a₂ = 6 * lam ^ 2 := by
  simp only [isBoussinesqSet4_iff, sq_eq_iff_eq_neg_sqrt_or_sqrt hr]
/-- Companion square-root wave-speed characterization for `IsBoussinesqSet5`. -/
theorem isBoussinesqSet5_sqrt_iff {lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} (hr : 0 ≤ 1 - 4 * lam * mu) :
    IsBoussinesqSet5 lam mu k a₀ a₁ a₂ b₁ b₂ ↔
      (k = -Real.sqrt (1 - 4 * lam * mu) ∨ k = Real.sqrt (1 - 4 * lam * mu)) ∧
        a₀ = 2 * lam * mu ∧ a₁ = 0 ∧ b₁ = 0 ∧ a₂ = 0 ∧ b₂ = 6 * mu ^ 2 := by
  simp only [isBoussinesqSet5_iff, sq_eq_iff_eq_neg_sqrt_or_sqrt hr]
/-- Companion square-root wave-speed characterization for `IsBoussinesqSet6`. -/
theorem isBoussinesqSet6_sqrt_iff {lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} (hr : 0 ≤ 1 - 16 * lam * mu) :
    IsBoussinesqSet6 lam mu k a₀ a₁ a₂ b₁ b₂ ↔
      (k = -Real.sqrt (1 - 16 * lam * mu) ∨ k = Real.sqrt (1 - 16 * lam * mu)) ∧
        a₀ = -4 * lam * mu ∧ a₁ = 0 ∧ b₁ = 0 ∧ a₂ = 6 * lam ^ 2 ∧ b₂ = 6 * mu ^ 2 := by
  simp only [isBoussinesqSet6_iff, sq_eq_iff_eq_neg_sqrt_or_sqrt hr]

private lemma coeff_zero_of_quad_deg_eq {c x y : ℝ} (hc : c ≠ 0)
    (h3 : 2 * c ^ 2 * x - 2 * x * y = 0) (h4 : 6 * c ^ 2 * y - y ^ 2 = 0) :
    x = 0 ∧ (y = 0 ∨ y = 6 * c ^ 2) := by
  have hy : y = 0 ∨ y = 6 * c ^ 2 := by
    rcases mul_eq_zero.mp (by linarith : y * (6 * c ^ 2 - y) = 0) with rfl | hsub
    · exact Or.inl rfl
    · exact Or.inr (by linarith)
  refine ⟨?_, hy⟩
  rcases hy with rfl | rfl
  · exact (mul_eq_zero.mp (by linarith : 2 * c ^ 2 * x = 0)).resolve_left
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hc))
  · exact (mul_eq_zero.mp (by linarith : (-10 * c ^ 2) * x = 0)).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc))

/-- **Complete algebraic classification**: when `lam ≠ 0` and `mu ≠ 0`, a non-constant Laurent
parameter tuple `(a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ b₁ ≠ 0 ∨ b₂ ≠ 0)` solves `IsBoussinesqAlgSystem` if and only
if it belongs to one of the six parameter families `IsBoussinesqSet1` .. `IsBoussinesqSet6`. -/
theorem isBoussinesqAlgSystem_iff_sets {lam mu k a₀ a₁ a₂ b₁ b₂ : ℝ} (hlam : lam ≠ 0)
    (hmu : mu ≠ 0) (hnonconst : a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ b₁ ≠ 0 ∨ b₂ ≠ 0) :
    IsBoussinesqAlgSystem lam mu k a₀ a₁ a₂ b₁ b₂ ↔
      IsBoussinesqSet1 lam mu k a₀ a₁ a₂ b₁ b₂ ∨ IsBoussinesqSet2 lam mu k a₀ a₁ a₂ b₁ b₂ ∨
      IsBoussinesqSet3 lam mu k a₀ a₁ a₂ b₁ b₂ ∨ IsBoussinesqSet4 lam mu k a₀ a₁ a₂ b₁ b₂ ∨
      IsBoussinesqSet5 lam mu k a₀ a₁ a₂ b₁ b₂ ∨ IsBoussinesqSet6 lam mu k a₀ a₁ a₂ b₁ b₂ := by
  constructor
  · intro halg
    rcases isBoussinesqAlgSystem_iff.mp halg with ⟨e4n, e3n, e2n, _, e0, _, e2p, e3p, e4p⟩
    obtain ⟨rfl, ha2⟩ := coeff_zero_of_quad_deg_eq hlam e3p e4p
    obtain ⟨rfl, hb2⟩ := coeff_zero_of_quad_deg_eq hmu e3n e4n
    rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
    · exfalso; rcases hnonconst with h | h | h | h <;> exact h rfl
    · have hb2_ne : 6 * mu ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hmu)
      have hk2 : k ^ 2 - 1 = 2 * a₀ - 8 * mu * lam := by
        have hfac : (6 * mu ^ 2) * (k ^ 2 - 1 - (2 * a₀ - 8 * mu * lam)) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hb2_ne)
      rw [hk2] at e0
      have ha0_eq : (a₀ - 6 * lam * mu) * (a₀ - 2 * lam * mu) = 0 := by linarith
      rcases mul_eq_zero.mp ha0_eq with h1 | h2
      · refine Or.inr (Or.inr (Or.inl ?_))
        rw [isBoussinesqSet3_iff]; exact ⟨by linarith, by linarith, rfl, rfl, rfl, rfl⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
        rw [isBoussinesqSet5_iff]; exact ⟨by linarith, by linarith, rfl, rfl, rfl, rfl⟩
    · have ha2_ne : 6 * lam ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hlam)
      have hk2 : k ^ 2 - 1 = 2 * a₀ - 8 * mu * lam := by
        have hfac : (6 * lam ^ 2) * (k ^ 2 - 1 - (2 * a₀ - 8 * mu * lam)) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left ha2_ne)
      rw [hk2] at e0
      have ha0_eq : (a₀ - 6 * lam * mu) * (a₀ - 2 * lam * mu) = 0 := by linarith
      rcases mul_eq_zero.mp ha0_eq with h1 | h2
      · refine Or.inr (Or.inl ?_)
        rw [isBoussinesqSet2_iff]; exact ⟨by linarith, by linarith, rfl, rfl, rfl, rfl⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        rw [isBoussinesqSet4_iff]; exact ⟨by linarith, by linarith, rfl, rfl, rfl, rfl⟩
    · have ha2_ne : 6 * lam ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hlam)
      have hk2 : k ^ 2 - 1 = 2 * a₀ - 8 * mu * lam := by
        have hfac : (6 * lam ^ 2) * (k ^ 2 - 1 - (2 * a₀ - 8 * mu * lam)) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left ha2_ne)
      rw [hk2] at e0
      have ha0_eq : (a₀ - 12 * lam * mu) * (a₀ + 4 * lam * mu) = 0 := by linarith
      rcases mul_eq_zero.mp ha0_eq with h1 | h2
      · refine Or.inl ?_
        rw [isBoussinesqSet1_iff]; exact ⟨by linarith, by linarith, rfl, rfl, rfl, rfl⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
        rw [isBoussinesqSet6_iff]; exact ⟨by linarith, by linarith, rfl, rfl, rfl, rfl⟩
  · rintro (hs | hs | hs | hs | hs | hs)
    · rcases isBoussinesqSet1_iff.mp hs with ⟨hk, ha0, rfl, rfl, rfl, rfl⟩
      rw [isBoussinesqAlgSystem_iff, hk, ha0]
      refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    · rcases isBoussinesqSet2_iff.mp hs with ⟨hk, ha0, rfl, rfl, rfl, rfl⟩
      rw [isBoussinesqAlgSystem_iff, hk, ha0]
      refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    · rcases isBoussinesqSet3_iff.mp hs with ⟨hk, ha0, rfl, rfl, rfl, rfl⟩
      rw [isBoussinesqAlgSystem_iff, hk, ha0]
      refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    · rcases isBoussinesqSet4_iff.mp hs with ⟨hk, ha0, rfl, rfl, rfl, rfl⟩
      rw [isBoussinesqAlgSystem_iff, hk, ha0]
      refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    · rcases isBoussinesqSet5_iff.mp hs with ⟨hk, ha0, rfl, rfl, rfl, rfl⟩
      rw [isBoussinesqAlgSystem_iff, hk, ha0]
      refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    · rcases isBoussinesqSet6_iff.mp hs with ⟨hk, ha0, rfl, rfl, rfl, rfl⟩
      rw [isBoussinesqAlgSystem_iff, hk, ha0]
      refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Integer-parameter real-wave-speed obstruction for Set 1 when `λ * μ < 0`. -/
theorem boussinesq_no_real_speed_int_neg_set1 :
    ∀ lam mu : ℤ, lam * mu < 0 → ¬ ∃ k : ℝ, k ^ 2 = 16 * (lam : ℝ) * (mu : ℝ) + 1 := by
  intro lam mu hneg ⟨k, hk⟩
  have hleR : (lam : ℝ) * (mu : ℝ) ≤ -1 := by exact_mod_cast (by omega : lam * mu ≤ -1)
  have hk_nonneg : 0 ≤ k ^ 2 := sq_nonneg k; linarith
/-- Integer-parameter real-wave-speed obstruction for Sets 2–3 when `λ * μ < 0`. -/
theorem boussinesq_no_real_speed_int_neg_set23 :
    ∀ lam mu : ℤ, lam * mu < 0 → ¬ ∃ k : ℝ, k ^ 2 = 4 * (lam : ℝ) * (mu : ℝ) + 1 := by
  intro lam mu hneg ⟨k, hk⟩
  have hleR : (lam : ℝ) * (mu : ℝ) ≤ -1 := by exact_mod_cast (by omega : lam * mu ≤ -1)
  have hk_nonneg : 0 ≤ k ^ 2 := sq_nonneg k; linarith
/-- Integer-parameter real-wave-speed obstruction for Sets 4–5 when `0 < λ * μ`. -/
theorem boussinesq_no_real_speed_int_pos_set45 :
    ∀ lam mu : ℤ, 0 < lam * mu → ¬ ∃ k : ℝ, k ^ 2 = 1 - 4 * (lam : ℝ) * (mu : ℝ) := by
  intro lam mu hpos ⟨k, hk⟩
  have hgeR : (1 : ℝ) ≤ (lam : ℝ) * (mu : ℝ) := by exact_mod_cast hpos
  have hk_nonneg : 0 ≤ k ^ 2 := sq_nonneg k; linarith
/-- Integer-parameter real-wave-speed obstruction for Set 6 when `0 < λ * μ`. -/
theorem boussinesq_no_real_speed_int_pos_set6 :
    ∀ lam mu : ℤ, 0 < lam * mu → ¬ ∃ k : ℝ, k ^ 2 = 1 - 16 * (lam : ℝ) * (mu : ℝ) := by
  intro lam mu hpos ⟨k, hk⟩
  have hgeR : (1 : ℝ) ≤ (lam : ℝ) * (mu : ℝ) := by exact_mod_cast hpos
  have hk_nonneg : 0 ≤ k ^ 2 := sq_nonneg k; linarith

/-! ### 4. Explicit Traveling-Wave Solutions `u₁`–`u₁₆` -/

/-- Exact trigonometric solution `u₁` (Solution 1(i), Set 1, `λ * μ > 0`). -/
noncomputable def boussinesqSol1 (α lam mu k C D x t : ℝ) : ℝ :=
  12 * lam * mu + 6 * lam ^ 2 * (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 +
    6 * mu ^ 2 * (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ)
/-- Exact hyperbolic solution `u₂` (Solution 1(ii), Set 1, `λ * μ < 0`). -/
noncomputable def boussinesqSol2 (α lam mu k C D x t : ℝ) : ℝ :=
  12 * lam * mu + 6 * lam ^ 2 * (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 +
    6 * mu ^ 2 * (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ)
/-- Exact rational solution `u₃` (Solution 1(iii), Set 1, `μ = 0`). -/
noncomputable def boussinesqSol3 (α k C D x t : ℝ) : ℝ :=
  6 * (C / (C * conformableWaveCoord k α x t + D)) ^ 2
/-- Exact trigonometric solution `u₄` (Solution 2(i), Set 2, `λ * μ > 0`). -/
noncomputable def boussinesqSol4 (α lam mu k C D x t : ℝ) : ℝ :=
  6 * lam * mu + 6 * lam ^ 2 * (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2
/-- Exact hyperbolic solution `u₅` (Solution 2(ii), Set 2, `λ * μ < 0`). -/
noncomputable def boussinesqSol5 (α lam mu k C D x t : ℝ) : ℝ :=
  6 * lam * mu + 6 * lam ^ 2 * (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2
/-- Exact rational solution `u₆` (Solution 2(iii), Set 2, `μ = 0`). -/
noncomputable def boussinesqSol6 (α k C D x t : ℝ) : ℝ :=
  6 * (C / (C * conformableWaveCoord k α x t + D)) ^ 2
/-- Exact trigonometric solution `u₇` (Solution 3(i), Set 3, `λ * μ > 0`). -/
noncomputable def boussinesqSol7 (α lam mu k C D x t : ℝ) : ℝ :=
  6 * lam * mu + 6 * mu ^ 2 *
    (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ)
/-- Exact hyperbolic solution `u₈` (Solution 3(ii), Set 3, `λ * μ < 0`). -/
noncomputable def boussinesqSol8 (α lam mu k C D x t : ℝ) : ℝ :=
  6 * lam * mu + 6 * mu ^ 2 *
    (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ)
/-- Exact trigonometric solution `u₉` (Solution 4(i), Set 4, `λ * μ > 0`). -/
noncomputable def boussinesqSol9 (α lam mu k C D x t : ℝ) : ℝ :=
  2 * lam * mu + 6 * lam ^ 2 * (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2
/-- Exact hyperbolic solution `u₁₀` (Solution 4(ii), Set 4, `λ * μ < 0`). -/
noncomputable def boussinesqSol10 (α lam mu k C D x t : ℝ) : ℝ :=
  2 * lam * mu + 6 * lam ^ 2 * (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2
/-- Exact rational solution `u₁₁` (Solution 4(iii), Set 4, `μ = 0`). -/
noncomputable def boussinesqSol11 (α k C D x t : ℝ) : ℝ :=
  6 * (C / (C * conformableWaveCoord k α x t + D)) ^ 2
/-- Exact trigonometric solution `u₁₂` (Solution 5(i), Set 5, `λ * μ > 0`). -/
noncomputable def boussinesqSol12 (α lam mu k C D x t : ℝ) : ℝ :=
  2 * lam * mu + 6 * mu ^ 2 *
    (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ)
/-- Exact hyperbolic solution `u₁₃` (Solution 5(ii), Set 5, `λ * μ < 0`). -/
noncomputable def boussinesqSol13 (α lam mu k C D x t : ℝ) : ℝ :=
  2 * lam * mu + 6 * mu ^ 2 *
    (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ)
/-- Exact trigonometric solution `u₁₄` (Solution 6(i), Set 6, `λ * μ > 0`). -/
noncomputable def boussinesqSol14 (α lam mu k C D x t : ℝ) : ℝ :=
  -4 * lam * mu + 6 * lam ^ 2 * (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 +
    6 * mu ^ 2 * (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ)
/-- Exact hyperbolic solution `u₁₅` (Solution 6(ii), Set 6, `λ * μ < 0`), preserving the inner
negation printed in the `W^(-2)` term of line 346. -/
noncomputable def boussinesqSol15 (α lam mu k C D x t : ℝ) : ℝ :=
  -4 * lam * mu + 6 * lam ^ 2 * (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 +
    6 * mu ^ 2 * (-(Real.sqrt |mu * lam| / lam) *
      (-(riccatiHypNum lam mu C D (conformableWaveCoord k α x t) /
        riccatiHypDenom lam mu C D (conformableWaveCoord k α x t)))) ^ (-2 : ℤ)
/-- Exact rational solution `u₁₆` (Solution 6(iii), Set 6, `μ = 0`). -/
noncomputable def boussinesqSol16 (α k C D x t : ℝ) : ℝ :=
  6 * (C / (C * conformableWaveCoord k α x t + D)) ^ 2

/-- Defining formula for `boussinesqSol1`. -/
theorem boussinesqSol1_def (α lam mu k C D x t : ℝ) :
    boussinesqSol1 α lam mu k C D x t = 12 * lam * mu +
      6 * lam ^ 2 * (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 +
      6 * mu ^ 2 * (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ) := by rfl
@[simp, grind =] theorem boussinesqSol1_apply (α lam mu k C D x t : ℝ) :
    boussinesqSol1 α lam mu k C D x t = 12 * lam * mu +
      6 * lam ^ 2 * (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 +
      6 * mu ^ 2 * (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ) := by rfl
/-- Defining formula for `boussinesqSol2`. -/
theorem boussinesqSol2_def (α lam mu k C D x t : ℝ) :
    boussinesqSol2 α lam mu k C D x t = 12 * lam * mu +
      6 * lam ^ 2 * (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 +
      6 * mu ^ 2 * (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ) := by rfl
@[simp, grind =] theorem boussinesqSol2_apply (α lam mu k C D x t : ℝ) :
    boussinesqSol2 α lam mu k C D x t = 12 * lam * mu +
      6 * lam ^ 2 * (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 +
      6 * mu ^ 2 * (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ) := by rfl
/-- Defining formula for `boussinesqSol3`. -/
theorem boussinesqSol3_def (α k C D x t : ℝ) :
    boussinesqSol3 α k C D x t = 6 * (C / (C * conformableWaveCoord k α x t + D)) ^ 2 := by rfl
@[simp, grind =] theorem boussinesqSol3_apply (α k C D x t : ℝ) :
    boussinesqSol3 α k C D x t = 6 * (C / (C * conformableWaveCoord k α x t + D)) ^ 2 := by rfl
/-- Defining formula for `boussinesqSol4`. -/
theorem boussinesqSol4_def (α lam mu k C D x t : ℝ) :
    boussinesqSol4 α lam mu k C D x t = 6 * lam * mu +
      6 * lam ^ 2 * (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 := by rfl
@[simp, grind =] theorem boussinesqSol4_apply (α lam mu k C D x t : ℝ) :
    boussinesqSol4 α lam mu k C D x t = 6 * lam * mu +
      6 * lam ^ 2 * (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 := by rfl
/-- Defining formula for `boussinesqSol5`. -/
theorem boussinesqSol5_def (α lam mu k C D x t : ℝ) :
    boussinesqSol5 α lam mu k C D x t = 6 * lam * mu +
      6 * lam ^ 2 * (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 := by rfl
@[simp, grind =] theorem boussinesqSol5_apply (α lam mu k C D x t : ℝ) :
    boussinesqSol5 α lam mu k C D x t = 6 * lam * mu +
      6 * lam ^ 2 * (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 := by rfl
/-- Defining formula for `boussinesqSol6`. -/
theorem boussinesqSol6_def (α k C D x t : ℝ) :
    boussinesqSol6 α k C D x t = 6 * (C / (C * conformableWaveCoord k α x t + D)) ^ 2 := by rfl
@[simp, grind =] theorem boussinesqSol6_apply (α k C D x t : ℝ) :
    boussinesqSol6 α k C D x t = 6 * (C / (C * conformableWaveCoord k α x t + D)) ^ 2 := by rfl
/-- Defining formula for `boussinesqSol7`. -/
theorem boussinesqSol7_def (α lam mu k C D x t : ℝ) :
    boussinesqSol7 α lam mu k C D x t = 6 * lam * mu + 6 * mu ^ 2 *
      (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ) := by rfl
@[simp, grind =] theorem boussinesqSol7_apply (α lam mu k C D x t : ℝ) :
    boussinesqSol7 α lam mu k C D x t = 6 * lam * mu + 6 * mu ^ 2 *
      (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ) := by rfl
/-- Defining formula for `boussinesqSol8`. -/
theorem boussinesqSol8_def (α lam mu k C D x t : ℝ) :
    boussinesqSol8 α lam mu k C D x t = 6 * lam * mu + 6 * mu ^ 2 *
      (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ) := by rfl
@[simp, grind =] theorem boussinesqSol8_apply (α lam mu k C D x t : ℝ) :
    boussinesqSol8 α lam mu k C D x t = 6 * lam * mu + 6 * mu ^ 2 *
      (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ) := by rfl
/-- Defining formula for `boussinesqSol9`. -/
theorem boussinesqSol9_def (α lam mu k C D x t : ℝ) :
    boussinesqSol9 α lam mu k C D x t = 2 * lam * mu +
      6 * lam ^ 2 * (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 := by rfl
@[simp, grind =] theorem boussinesqSol9_apply (α lam mu k C D x t : ℝ) :
    boussinesqSol9 α lam mu k C D x t = 2 * lam * mu +
      6 * lam ^ 2 * (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 := by rfl
/-- Defining formula for `boussinesqSol10`. -/
theorem boussinesqSol10_def (α lam mu k C D x t : ℝ) :
    boussinesqSol10 α lam mu k C D x t = 2 * lam * mu +
      6 * lam ^ 2 * (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 := by rfl
@[simp, grind =] theorem boussinesqSol10_apply (α lam mu k C D x t : ℝ) :
    boussinesqSol10 α lam mu k C D x t = 2 * lam * mu +
      6 * lam ^ 2 * (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 := by rfl
/-- Defining formula for `boussinesqSol11`. -/
theorem boussinesqSol11_def (α k C D x t : ℝ) :
    boussinesqSol11 α k C D x t = 6 * (C / (C * conformableWaveCoord k α x t + D)) ^ 2 := by rfl
@[simp, grind =] theorem boussinesqSol11_apply (α k C D x t : ℝ) :
    boussinesqSol11 α k C D x t = 6 * (C / (C * conformableWaveCoord k α x t + D)) ^ 2 := by rfl
/-- Defining formula for `boussinesqSol12`. -/
theorem boussinesqSol12_def (α lam mu k C D x t : ℝ) :
    boussinesqSol12 α lam mu k C D x t = 2 * lam * mu + 6 * mu ^ 2 *
      (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ) := by rfl
@[simp, grind =] theorem boussinesqSol12_apply (α lam mu k C D x t : ℝ) :
    boussinesqSol12 α lam mu k C D x t = 2 * lam * mu + 6 * mu ^ 2 *
      (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ) := by rfl
/-- Defining formula for `boussinesqSol13`. -/
theorem boussinesqSol13_def (α lam mu k C D x t : ℝ) :
    boussinesqSol13 α lam mu k C D x t = 2 * lam * mu + 6 * mu ^ 2 *
      (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ) := by rfl
@[simp, grind =] theorem boussinesqSol13_apply (α lam mu k C D x t : ℝ) :
    boussinesqSol13 α lam mu k C D x t = 2 * lam * mu + 6 * mu ^ 2 *
      (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ) := by rfl
/-- Defining formula for `boussinesqSol14`. -/
theorem boussinesqSol14_def (α lam mu k C D x t : ℝ) :
    boussinesqSol14 α lam mu k C D x t = -4 * lam * mu +
      6 * lam ^ 2 * (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 +
      6 * mu ^ 2 * (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ) := by rfl
@[simp, grind =] theorem boussinesqSol14_apply (α lam mu k C D x t : ℝ) :
    boussinesqSol14 α lam mu k C D x t = -4 * lam * mu +
      6 * lam ^ 2 * (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 +
      6 * mu ^ 2 * (riccatiTrigRatio lam mu C D (conformableWaveCoord k α x t)) ^ (-2 : ℤ) := by rfl
/-- Defining formula for `boussinesqSol15`. -/
theorem boussinesqSol15_def (α lam mu k C D x t : ℝ) :
    boussinesqSol15 α lam mu k C D x t = -4 * lam * mu +
      6 * lam ^ 2 * (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 +
      6 * mu ^ 2 * (-(Real.sqrt |mu * lam| / lam) *
        (-(riccatiHypNum lam mu C D (conformableWaveCoord k α x t) /
          riccatiHypDenom lam mu C D (conformableWaveCoord k α x t)))) ^ (-2 : ℤ) := by rfl
@[simp, grind =] theorem boussinesqSol15_apply (α lam mu k C D x t : ℝ) :
    boussinesqSol15 α lam mu k C D x t = -4 * lam * mu +
      6 * lam ^ 2 * (riccatiHypRatio lam mu C D (conformableWaveCoord k α x t)) ^ 2 +
      6 * mu ^ 2 * (-(Real.sqrt |mu * lam| / lam) *
        (-(riccatiHypNum lam mu C D (conformableWaveCoord k α x t) /
          riccatiHypDenom lam mu C D (conformableWaveCoord k α x t)))) ^ (-2 : ℤ) := by rfl
/-- Defining formula for `boussinesqSol16`. -/
theorem boussinesqSol16_def (α k C D x t : ℝ) :
    boussinesqSol16 α k C D x t = 6 * (C / (C * conformableWaveCoord k α x t + D)) ^ 2 := by rfl
@[simp, grind =] theorem boussinesqSol16_apply (α k C D x t : ℝ) :
    boussinesqSol16 α k C D x t = 6 * (C / (C * conformableWaveCoord k α x t + D)) ^ 2 := by rfl

private lemma zpow_neg_two_eq_inv_sq (r : ℝ) : r ^ (-2 : ℤ) = (r ^ 2)⁻¹ := by simp [zpow_neg]

/-- Equivalence between the rational Laurent expansion `laurentDegTwo 0 0 (6 * lam^2) 0 0` and
`6 * (C / (C * ε + D)) ^ 2` whenever `lam ≠ 0`. -/
theorem laurentDegTwo_riccatiRatRatio_eq {lam : ℝ} (hlam : lam ≠ 0) (C D ε : ℝ) :
    laurentDegTwo 0 0 (6 * lam ^ 2) 0 0 (riccatiRatRatio lam C D) ε =
      6 * (C / (C * ε + D)) ^ 2 := by
  simp only [laurentDegTwo_apply, riccatiRatRatio_apply, zero_mul, add_zero, zero_add]
  field_simp [hlam]

/-- Equivalence showing `boussinesqSol15` agrees everywhere with the even `laurentDegTwo`
expansion in `riccatiHypRatio`. -/
theorem boussinesqSol15_eq_laurentDegTwo (α lam mu k C D x t : ℝ) :
    boussinesqSol15 α lam mu k C D x t =
      laurentDegTwo (-4 * lam * mu) 0 (6 * lam ^ 2) 0 (6 * mu ^ 2)
        (riccatiHypRatio lam mu C D) (conformableWaveCoord k α x t) := by
  simp only [boussinesqSol15_apply, laurentDegTwo_apply, riccatiHypRatio_apply,
    zpow_neg_two_eq_inv_sq, zero_mul, add_zero]
  have hsq : (-(Real.sqrt |mu * lam| / lam) *
      (-(riccatiHypNum lam mu C D (conformableWaveCoord k α x t) /
        riccatiHypDenom lam mu C D (conformableWaveCoord k α x t)))) ^ 2 =
      (-(Real.sqrt |mu * lam| / lam) *
        (riccatiHypNum lam mu C D (conformableWaveCoord k α x t) /
          riccatiHypDenom lam mu C D (conformableWaveCoord k α x t))) ^ 2 := by ring
  rw [hsq]

private lemma boussinesq_trig_bipole_pde {α lam mu k a₀ a₂ b₂ C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hpos : 0 < lam * mu)
    (halg : IsBoussinesqAlgSystem lam mu k a₀ 0 a₂ 0 b₂) :
    IsConformableBoussinesqSolOn α
      (fun x t ↦ laurentDegTwo a₀ 0 a₂ 0 b₂ (riccatiTrigRatio lam mu C D)
        (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiTrigNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  let S := {ε | riccatiTrigDenom lam mu C D ε ≠ 0 ∧ riccatiTrigNum lam mu C D ε ≠ 0}
  obtain ⟨hS, hw⟩ := isOpen_and_isRiccatiSolOn_riccatiTrigBipole hpos C D
  have hw_ne : ∀ ε ∈ S, riccatiTrigRatioSigned lam mu C D ε ≠ 0 :=
    fun _ hε ↦ riccatiTrigRatioSigned_ne_zero hpos hε.1 hε.2
  obtain ⟨hC4, hred⟩ := isBoussinesqReducedODEOn_laurentDegTwo hS hw (Or.inr hw_ne) halg
  have hpde := isConformableBoussinesqSolOn_of_reducedODE hα hS hC4 hred
  refine fun p hp ↦ ?_
  have hc : (fun x t ↦ laurentDegTwo a₀ 0 a₂ 0 b₂ (riccatiTrigRatio lam mu C D)
      (conformableWaveCoord k α x t)) = fun x t ↦ laurentDegTwo a₀ 0 a₂ 0 b₂
        (riccatiTrigRatioSigned lam mu C D) (conformableWaveCoord k α x t) := by
    ext x t; exact laurentDegTwo_riccatiTrigRatio_eq_signed hpos a₀ a₂ b₂ C D _
  rw [hc]; exact hpde p hp

private lemma boussinesq_trig_pole_pde {α lam mu k a₀ a₂ C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hpos : 0 < lam * mu)
    (halg : IsBoussinesqAlgSystem lam mu k a₀ 0 a₂ 0 0) :
    IsConformableBoussinesqSolOn α
      (fun x t ↦ laurentDegTwo a₀ 0 a₂ 0 0 (riccatiTrigRatio lam mu C D)
        (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  obtain ⟨hS, hw⟩ := isOpen_and_isRiccatiSolOn_riccatiTrigRatioSigned hpos C D
  obtain ⟨hC4, hred⟩ := isBoussinesqReducedODEOn_laurentDegTwo hS hw (Or.inl ⟨rfl, rfl⟩) halg
  have hpde := isConformableBoussinesqSolOn_of_reducedODE hα hS hC4 hred
  refine fun p hp ↦ ?_
  have hc : (fun x t ↦ laurentDegTwo a₀ 0 a₂ 0 0 (riccatiTrigRatio lam mu C D)
      (conformableWaveCoord k α x t)) = fun x t ↦ laurentDegTwo a₀ 0 a₂ 0 0
        (riccatiTrigRatioSigned lam mu C D) (conformableWaveCoord k α x t) := by
    ext x t; exact laurentDegTwo_riccatiTrigRatio_eq_signed hpos a₀ a₂ 0 C D _
  rw [hc]; exact hpde p hp

private lemma boussinesq_hyp_bipole_pde {α lam mu k a₀ a₂ b₂ C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hneg : lam * mu < 0)
    (halg : IsBoussinesqAlgSystem lam mu k a₀ 0 a₂ 0 b₂) :
    IsConformableBoussinesqSolOn α
      (fun x t ↦ laurentDegTwo a₀ 0 a₂ 0 b₂ (riccatiHypRatio lam mu C D)
        (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiHypNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  let S := {ε | riccatiHypDenom lam mu C D ε ≠ 0 ∧ riccatiHypNum lam mu C D ε ≠ 0}
  have hS := isOpen_riccatiHypBipoleDom lam mu C D
  have hw := (isRiccatiSolOn_riccatiHypRatio hneg C D).mono (fun _ (h : _ ∈ S) ↦ h.1)
  have hw_ne : ∀ ε ∈ S, riccatiHypRatio lam mu C D ε ≠ 0 :=
    fun _ hε ↦ riccatiHypRatio_ne_zero hneg hε.1 hε.2
  obtain ⟨hC4, hred⟩ := isBoussinesqReducedODEOn_laurentDegTwo hS hw (Or.inr hw_ne) halg
  exact isConformableBoussinesqSolOn_of_reducedODE hα hS hC4 hred

private lemma boussinesq_hyp_pole_pde {α lam mu k a₀ a₂ C D : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hneg : lam * mu < 0)
    (halg : IsBoussinesqAlgSystem lam mu k a₀ 0 a₂ 0 0) :
    IsConformableBoussinesqSolOn α
      (fun x t ↦ laurentDegTwo a₀ 0 a₂ 0 0 (riccatiHypRatio lam mu C D)
        (conformableWaveCoord k α x t))
      {p | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  let S := {ε | riccatiHypDenom lam mu C D ε ≠ 0}
  have hS := isOpen_riccatiHypDom lam mu C D
  obtain ⟨hC4, hred⟩ := isBoussinesqReducedODEOn_laurentDegTwo hS
    (isRiccatiSolOn_riccatiHypRatio hneg C D) (Or.inl ⟨rfl, rfl⟩) halg
  exact isConformableBoussinesqSolOn_of_reducedODE hα hS hC4 hred

private lemma boussinesq_rat_pde {α k C D : ℝ} (hα : α ∈ Set.Ioc 0 1) (hk : k = -1 ∨ k = 1) :
    IsConformableBoussinesqSolOn α
      (fun x t ↦ 6 * (C / (C * conformableWaveCoord k α x t + D)) ^ 2)
      {p | 0 < p.2 ∧ C * conformableWaveCoord k α p.1 p.2 + D ≠ 0} := by
  let S := {ε | C * ε + D ≠ 0}
  have hS := isOpen_riccatiRatDom C D
  have hk2 : k ^ 2 = 1 := by rcases hk with rfl | rfl <;> norm_num
  have halg : IsBoussinesqAlgSystem 1 0 k 0 0 6 0 0 := by
    rw [isBoussinesqAlgSystem_iff, hk2]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  obtain ⟨hC4, hred⟩ := isBoussinesqReducedODEOn_laurentDegTwo hS
    (isRiccatiSolOn_riccatiRatRatio one_ne_zero C D) (Or.inl ⟨rfl, rfl⟩) halg
  have hpde := isConformableBoussinesqSolOn_of_reducedODE hα hS hC4 hred
  refine fun p hp ↦ ?_
  have hc : (fun x t ↦ 6 * (C / (C * conformableWaveCoord k α x t + D)) ^ 2) =
      fun x t ↦ laurentDegTwo 0 0 (6 * (1 : ℝ) ^ 2) 0 0 (riccatiRatRatio 1 C D)
        (conformableWaveCoord k α x t) := by
    ext x t; exact (laurentDegTwo_riccatiRatRatio_eq one_ne_zero C D _).symm
  rw [hc]; simpa using hpde p hp

private lemma alg_of_set_eqs {lam mu k r a₀ a₂ b₂ : ℝ} (hk : k = -Real.sqrt r ∨ k = Real.sqrt r)
    (hr : 0 ≤ r) (e4n : 6 * mu ^ 2 * b₂ - b₂ ^ 2 = 0)
    (e2n : 8 * mu * lam * b₂ + (r - 1) * b₂ - 2 * b₂ * a₀ = 0)
    (e0 : 2 * lam ^ 2 * b₂ + 2 * mu ^ 2 * a₂ + (r - 1) * a₀ - a₀ ^ 2 - 2 * b₂ * a₂ = 0)
    (e2p : 8 * mu * lam * a₂ + (r - 1) * a₂ - 2 * a₂ * a₀ = 0)
    (e4p : 6 * lam ^ 2 * a₂ - a₂ ^ 2 = 0) :
    IsBoussinesqAlgSystem lam mu k a₀ 0 a₂ 0 b₂ := by
  have hk2 : k ^ 2 = r := (sq_eq_iff_eq_neg_sqrt_or_sqrt hr).mpr hk
  rw [isBoussinesqAlgSystem_iff, hk2]
  exact ⟨e4n, by ring, by simpa using e2n, by ring, by simpa using e0, by ring,
    by simpa using e2p, by ring, e4p⟩

/-- Solution `u₁` (Set 1, trigonometric, `λ * μ > 0`) solves the conformable Boussinesq PDE. -/
theorem isConformableBoussinesqSolOn_boussinesqSol1 {α lam mu k C D : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hpos : 0 < lam * mu)
    (hk : k = -Real.sqrt (16 * lam * mu + 1) ∨ k = Real.sqrt (16 * lam * mu + 1)) :
    IsConformableBoussinesqSolOn α (boussinesqSol1 α lam mu k C D)
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiTrigNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  have hc : boussinesqSol1 α lam mu k C D = fun x t ↦ laurentDegTwo (12 * lam * mu) 0
      (6 * lam ^ 2) 0 (6 * mu ^ 2) (riccatiTrigRatio lam mu C D)
        (conformableWaveCoord k α x t) := by
    ext x t; simp [boussinesqSol1_apply, laurentDegTwo_apply]
  rw [hc]; exact boussinesq_trig_bipole_pde hα hpos
    (alg_of_set_eqs hk (by linarith) (by ring) (by ring) (by ring) (by ring) (by ring))
/-- Solution `u₂` (Set 1, hyperbolic, `λ * μ < 0`, `0 ≤ 16 λ μ + 1`) solves the Boussinesq PDE. -/
theorem isConformableBoussinesqSolOn_boussinesqSol2 {α lam mu k C D : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hneg : lam * mu < 0) (hr : 0 ≤ 16 * lam * mu + 1)
    (hk : k = -Real.sqrt (16 * lam * mu + 1) ∨ k = Real.sqrt (16 * lam * mu + 1)) :
    IsConformableBoussinesqSolOn α (boussinesqSol2 α lam mu k C D)
      {p | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiHypNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  have hc : boussinesqSol2 α lam mu k C D = fun x t ↦ laurentDegTwo (12 * lam * mu) 0
      (6 * lam ^ 2) 0 (6 * mu ^ 2) (riccatiHypRatio lam mu C D)
        (conformableWaveCoord k α x t) := by
    ext x t; simp [boussinesqSol2_apply, laurentDegTwo_apply]
  rw [hc]; exact boussinesq_hyp_bipole_pde hα hneg
    (alg_of_set_eqs hk hr (by ring) (by ring) (by ring) (by ring) (by ring))
/-- Solution `u₃` (Set 1, rational, `μ = 0`, `k = ∓ 1`) solves the conformable Boussinesq PDE. -/
theorem isConformableBoussinesqSolOn_boussinesqSol3 {α k C D : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hk : k = -1 ∨ k = 1) : IsConformableBoussinesqSolOn α (boussinesqSol3 α k C D)
      {p | 0 < p.2 ∧ C * conformableWaveCoord k α p.1 p.2 + D ≠ 0} := boussinesq_rat_pde hα hk
/-- Solution `u₄` (Set 2, trigonometric, `λ * μ > 0`) solves the conformable Boussinesq PDE. -/
theorem isConformableBoussinesqSolOn_boussinesqSol4 {α lam mu k C D : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hpos : 0 < lam * mu)
    (hk : k = -Real.sqrt (4 * lam * mu + 1) ∨ k = Real.sqrt (4 * lam * mu + 1)) :
    IsConformableBoussinesqSolOn α (boussinesqSol4 α lam mu k C D)
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  have hc : boussinesqSol4 α lam mu k C D = fun x t ↦ laurentDegTwo (6 * lam * mu) 0
      (6 * lam ^ 2) 0 0 (riccatiTrigRatio lam mu C D) (conformableWaveCoord k α x t) := by
    ext x t; simp [boussinesqSol4_apply, laurentDegTwo_apply]
  rw [hc]; exact boussinesq_trig_pole_pde hα hpos
    (alg_of_set_eqs hk (by linarith) (by ring) (by ring) (by ring) (by ring) (by ring))
/-- Solution `u₅` (Set 2, hyperbolic, `λ * μ < 0`, `0 ≤ 4 λ μ + 1`) solves the Boussinesq PDE. -/
theorem isConformableBoussinesqSolOn_boussinesqSol5 {α lam mu k C D : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hneg : lam * mu < 0) (hr : 0 ≤ 4 * lam * mu + 1)
    (hk : k = -Real.sqrt (4 * lam * mu + 1) ∨ k = Real.sqrt (4 * lam * mu + 1)) :
    IsConformableBoussinesqSolOn α (boussinesqSol5 α lam mu k C D)
      {p | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  have hc : boussinesqSol5 α lam mu k C D = fun x t ↦ laurentDegTwo (6 * lam * mu) 0
      (6 * lam ^ 2) 0 0 (riccatiHypRatio lam mu C D) (conformableWaveCoord k α x t) := by
    ext x t; simp [boussinesqSol5_apply, laurentDegTwo_apply]
  rw [hc]; exact boussinesq_hyp_pole_pde hα hneg
    (alg_of_set_eqs hk hr (by ring) (by ring) (by ring) (by ring) (by ring))
/-- Solution `u₆` (Set 2, rational, `μ = 0`, `k = ∓ 1`) solves the conformable Boussinesq PDE. -/
theorem isConformableBoussinesqSolOn_boussinesqSol6 {α k C D : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hk : k = -1 ∨ k = 1) : IsConformableBoussinesqSolOn α (boussinesqSol6 α k C D)
      {p | 0 < p.2 ∧ C * conformableWaveCoord k α p.1 p.2 + D ≠ 0} := boussinesq_rat_pde hα hk
/-- Solution `u₇` (Set 3, trigonometric, `λ * μ > 0`) solves the conformable Boussinesq PDE. -/
theorem isConformableBoussinesqSolOn_boussinesqSol7 {α lam mu k C D : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hpos : 0 < lam * mu)
    (hk : k = -Real.sqrt (4 * lam * mu + 1) ∨ k = Real.sqrt (4 * lam * mu + 1)) :
    IsConformableBoussinesqSolOn α (boussinesqSol7 α lam mu k C D)
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiTrigNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  have hc : boussinesqSol7 α lam mu k C D = fun x t ↦ laurentDegTwo (6 * lam * mu) 0 0 0
      (6 * mu ^ 2) (riccatiTrigRatio lam mu C D) (conformableWaveCoord k α x t) := by
    ext x t; simp [boussinesqSol7_apply, laurentDegTwo_apply]
  rw [hc]; exact boussinesq_trig_bipole_pde hα hpos
    (alg_of_set_eqs hk (by linarith) (by ring) (by ring) (by ring) (by ring) (by ring))
/-- Solution `u₈` (Set 3, hyperbolic, `λ * μ < 0`, `0 ≤ 4 λ μ + 1`) solves the Boussinesq PDE. -/
theorem isConformableBoussinesqSolOn_boussinesqSol8 {α lam mu k C D : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hneg : lam * mu < 0) (hr : 0 ≤ 4 * lam * mu + 1)
    (hk : k = -Real.sqrt (4 * lam * mu + 1) ∨ k = Real.sqrt (4 * lam * mu + 1)) :
    IsConformableBoussinesqSolOn α (boussinesqSol8 α lam mu k C D)
      {p | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiHypNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  have hc : boussinesqSol8 α lam mu k C D = fun x t ↦ laurentDegTwo (6 * lam * mu) 0 0 0
      (6 * mu ^ 2) (riccatiHypRatio lam mu C D) (conformableWaveCoord k α x t) := by
    ext x t; simp [boussinesqSol8_apply, laurentDegTwo_apply]
  rw [hc]; exact boussinesq_hyp_bipole_pde hα hneg
    (alg_of_set_eqs hk hr (by ring) (by ring) (by ring) (by ring) (by ring))
/-- Solution `u₉` (Set 4, trigonometric, `λ * μ > 0`, `0 ≤ 1 - 4 λ μ`) solves the PDE. -/
theorem isConformableBoussinesqSolOn_boussinesqSol9 {α lam mu k C D : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hpos : 0 < lam * mu) (hr : 0 ≤ 1 - 4 * lam * mu)
    (hk : k = -Real.sqrt (1 - 4 * lam * mu) ∨ k = Real.sqrt (1 - 4 * lam * mu)) :
    IsConformableBoussinesqSolOn α (boussinesqSol9 α lam mu k C D)
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  have hc : boussinesqSol9 α lam mu k C D = fun x t ↦ laurentDegTwo (2 * lam * mu) 0
      (6 * lam ^ 2) 0 0 (riccatiTrigRatio lam mu C D) (conformableWaveCoord k α x t) := by
    ext x t; simp [boussinesqSol9_apply, laurentDegTwo_apply]
  rw [hc]; exact boussinesq_trig_pole_pde hα hpos
    (alg_of_set_eqs hk hr (by ring) (by ring) (by ring) (by ring) (by ring))
/-- Solution `u₁₀` (Set 4, hyperbolic, `λ * μ < 0`) solves the conformable Boussinesq PDE. -/
theorem isConformableBoussinesqSolOn_boussinesqSol10 {α lam mu k C D : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hneg : lam * mu < 0)
    (hk : k = -Real.sqrt (1 - 4 * lam * mu) ∨ k = Real.sqrt (1 - 4 * lam * mu)) :
    IsConformableBoussinesqSolOn α (boussinesqSol10 α lam mu k C D)
      {p | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  have hc : boussinesqSol10 α lam mu k C D = fun x t ↦ laurentDegTwo (2 * lam * mu) 0
      (6 * lam ^ 2) 0 0 (riccatiHypRatio lam mu C D) (conformableWaveCoord k α x t) := by
    ext x t; simp [boussinesqSol10_apply, laurentDegTwo_apply]
  rw [hc]; exact boussinesq_hyp_pole_pde hα hneg
    (alg_of_set_eqs hk (by linarith) (by ring) (by ring) (by ring) (by ring) (by ring))
/-- Solution `u₁₁` (Set 4, rational, `μ = 0`, `k = ∓ 1`) solves the conformable Boussinesq PDE. -/
theorem isConformableBoussinesqSolOn_boussinesqSol11 {α k C D : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hk : k = -1 ∨ k = 1) : IsConformableBoussinesqSolOn α (boussinesqSol11 α k C D)
      {p | 0 < p.2 ∧ C * conformableWaveCoord k α p.1 p.2 + D ≠ 0} := boussinesq_rat_pde hα hk
/-- Solution `u₁₂` (Set 5, trigonometric, `λ * μ > 0`, `0 ≤ 1 - 4 λ μ`) solves the PDE. -/
theorem isConformableBoussinesqSolOn_boussinesqSol12 {α lam mu k C D : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hpos : 0 < lam * mu) (hr : 0 ≤ 1 - 4 * lam * mu)
    (hk : k = -Real.sqrt (1 - 4 * lam * mu) ∨ k = Real.sqrt (1 - 4 * lam * mu)) :
    IsConformableBoussinesqSolOn α (boussinesqSol12 α lam mu k C D)
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiTrigNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  have hc : boussinesqSol12 α lam mu k C D = fun x t ↦ laurentDegTwo (2 * lam * mu) 0 0 0
      (6 * mu ^ 2) (riccatiTrigRatio lam mu C D) (conformableWaveCoord k α x t) := by
    ext x t; simp [boussinesqSol12_apply, laurentDegTwo_apply]
  rw [hc]; exact boussinesq_trig_bipole_pde hα hpos
    (alg_of_set_eqs hk hr (by ring) (by ring) (by ring) (by ring) (by ring))
/-- Solution `u₁₃` (Set 5, hyperbolic, `λ * μ < 0`) solves the conformable Boussinesq PDE. -/
theorem isConformableBoussinesqSolOn_boussinesqSol13 {α lam mu k C D : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hneg : lam * mu < 0)
    (hk : k = -Real.sqrt (1 - 4 * lam * mu) ∨ k = Real.sqrt (1 - 4 * lam * mu)) :
    IsConformableBoussinesqSolOn α (boussinesqSol13 α lam mu k C D)
      {p | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiHypNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  have hc : boussinesqSol13 α lam mu k C D = fun x t ↦ laurentDegTwo (2 * lam * mu) 0 0 0
      (6 * mu ^ 2) (riccatiHypRatio lam mu C D) (conformableWaveCoord k α x t) := by
    ext x t; simp [boussinesqSol13_apply, laurentDegTwo_apply]
  rw [hc]; exact boussinesq_hyp_bipole_pde hα hneg
    (alg_of_set_eqs hk (by linarith) (by ring) (by ring) (by ring) (by ring) (by ring))
/-- Solution `u₁₄` (Set 6, trigonometric, `λ * μ > 0`, `0 ≤ 1 - 16 λ μ`) solves the PDE. -/
theorem isConformableBoussinesqSolOn_boussinesqSol14 {α lam mu k C D : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hpos : 0 < lam * mu) (hr : 0 ≤ 1 - 16 * lam * mu)
    (hk : k = -Real.sqrt (1 - 16 * lam * mu) ∨ k = Real.sqrt (1 - 16 * lam * mu)) :
    IsConformableBoussinesqSolOn α (boussinesqSol14 α lam mu k C D)
      {p | 0 < p.2 ∧ riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiTrigNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  have hc : boussinesqSol14 α lam mu k C D = fun x t ↦ laurentDegTwo (-4 * lam * mu) 0
      (6 * lam ^ 2) 0 (6 * mu ^ 2) (riccatiTrigRatio lam mu C D)
        (conformableWaveCoord k α x t) := by
    ext x t; simp [boussinesqSol14_apply, laurentDegTwo_apply]
  rw [hc]; exact boussinesq_trig_bipole_pde hα hpos
    (alg_of_set_eqs hk hr (by ring) (by ring) (by ring) (by ring) (by ring))
/-- Solution `u₁₅` (Set 6, hyperbolic, `λ * μ < 0`) solves the conformable Boussinesq PDE. -/
theorem isConformableBoussinesqSolOn_boussinesqSol15 {α lam mu k C D : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hneg : lam * mu < 0)
    (hk : k = -Real.sqrt (1 - 16 * lam * mu) ∨ k = Real.sqrt (1 - 16 * lam * mu)) :
    IsConformableBoussinesqSolOn α (boussinesqSol15 α lam mu k C D)
      {p | 0 < p.2 ∧ riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiHypNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} := by
  have hc : boussinesqSol15 α lam mu k C D = fun x t ↦ laurentDegTwo (-4 * lam * mu) 0
      (6 * lam ^ 2) 0 (6 * mu ^ 2) (riccatiHypRatio lam mu C D)
        (conformableWaveCoord k α x t) := by
    ext x t; exact boussinesqSol15_eq_laurentDegTwo α lam mu k C D x t
  rw [hc]; exact boussinesq_hyp_bipole_pde hα hneg
    (alg_of_set_eqs hk (by linarith) (by ring) (by ring) (by ring) (by ring) (by ring))
/-- Solution `u₁₆` (Set 6, rational, `μ = 0`, `k = ∓ 1`) solves the conformable Boussinesq PDE. -/
theorem isConformableBoussinesqSolOn_boussinesqSol16 {α k C D : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hk : k = -1 ∨ k = 1) : IsConformableBoussinesqSolOn α (boussinesqSol16 α k C D)
      {p | 0 < p.2 ∧ C * conformableWaveCoord k α p.1 p.2 + D ≠ 0} := boussinesq_rat_pde hα hk

/-! ### 5. Open Nonempty Domains and Non-Vacuity Witnesses -/

private lemma continuousOn_conformableWaveCoord_upper (k α : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ conformableWaveCoord k α p.1 p.2)
      {p : ℝ × ℝ | 0 < p.2} := by
  have hfn : (fun p : ℝ × ℝ ↦ conformableWaveCoord k α p.1 p.2) =
      fun p : ℝ × ℝ ↦ p.1 + k * (p.2 ^ α / α) := by
    ext p; exact conformableWaveCoord_apply k α p.1 p.2
  rw [hfn]
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ α) {p : ℝ × ℝ | 0 < p.2} :=
    continuousOn_snd.rpow_const fun _ hp ↦ Or.inl hp.ne'
  exact continuousOn_fst.add ((h2.div_const α).const_mul k)

private lemma isOpen_wave_preimage {S : Set ℝ} (hS : IsOpen S) (k α : ℝ) :
    IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ conformableWaveCoord k α p.1 p.2 ∈ S} :=
  (continuousOn_conformableWaveCoord_upper k α).isOpen_inter_preimage
    (isOpen_lt continuous_const continuous_snd) hS

private lemma exists_wave_mem_of_exists {S : Set ℝ} (hS : ∃ ε : ℝ, ε ∈ S) (k α : ℝ) :
    ∃ p : ℝ × ℝ, 0 < p.2 ∧ conformableWaveCoord k α p.1 p.2 ∈ S := by
  obtain ⟨ε, hε⟩ := hS
  refine ⟨(ε - k * ((1 : ℝ) ^ α / α), 1), zero_lt_one, ?_⟩
  simpa [conformableWaveCoord_apply] using hε

/-- Openness and nonemptiness of the trigonometric bipole domain (`u₁, u₇, u₁₂, u₁₄`). -/
theorem isOpen_and_nonempty_boussinesqTrigBipoleDom {α lam mu k C D : ℝ}
    (hpos : 0 < lam * mu) (hCD : C ≠ 0 ∨ D ≠ 0) :
    IsOpen {p : ℝ × ℝ | 0 < p.2 ∧
        riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiTrigNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} ∧
      ∃ p : ℝ × ℝ, 0 < p.2 ∧
        riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiTrigNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 :=
  ⟨isOpen_wave_preimage (isOpen_and_isRiccatiSolOn_riccatiTrigBipole hpos C D).1 k α,
    exists_wave_mem_of_exists
      (S := {ε | riccatiTrigDenom lam mu C D ε ≠ 0 ∧ riccatiTrigNum lam mu C D ε ≠ 0})
      (exists_riccatiTrigBipoleDom hpos hCD) k α⟩

/-- Openness and nonemptiness of the trigonometric denominator domain (`u₄, u₉`). -/
theorem isOpen_and_nonempty_boussinesqTrigDom {α lam mu k C D : ℝ}
    (hpos : 0 < lam * mu) (hCD : C ≠ 0 ∨ D ≠ 0) :
    IsOpen {p : ℝ × ℝ | 0 < p.2 ∧
        riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} ∧
      ∃ p : ℝ × ℝ, 0 < p.2 ∧
        riccatiTrigDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 :=
  ⟨isOpen_wave_preimage (isOpen_and_isRiccatiSolOn_riccatiTrigRatioSigned hpos C D).1 k α,
    exists_wave_mem_of_exists (S := {ε | riccatiTrigDenom lam mu C D ε ≠ 0})
      (exists_riccatiTrigDom hpos hCD) k α⟩

/-- Openness and nonemptiness of the hyperbolic bipole domain (`u₂, u₈, u₁₃, u₁₅`). -/
theorem isOpen_and_nonempty_boussinesqHypBipoleDom {α lam mu k C D : ℝ}
    (hneg : lam * mu < 0) (hC : C ≠ 0) :
    IsOpen {p : ℝ × ℝ | 0 < p.2 ∧
        riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiHypNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} ∧
      ∃ p : ℝ × ℝ, 0 < p.2 ∧
        riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 ∧
        riccatiHypNum lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 := by
  obtain ⟨ε, hden, hnum⟩ := exists_riccatiHypBipoleDom (lam := lam) (mu := mu) (D := D) hneg hC
  exact ⟨isOpen_wave_preimage (isOpen_riccatiHypBipoleDom lam mu C D) k α,
    exists_wave_mem_of_exists (⟨ε, hden, hnum⟩ : ∃ ε,
      ε ∈ {ε | riccatiHypDenom lam mu C D ε ≠ 0 ∧ riccatiHypNum lam mu C D ε ≠ 0}) k α⟩

/-- Openness and nonemptiness of the hyperbolic denominator domain (`u₅, u₁₀`). -/
theorem isOpen_and_nonempty_boussinesqHypDom {α lam mu k C D : ℝ}
    (hneg : lam * mu < 0) (hC : C ≠ 0) :
    IsOpen {p : ℝ × ℝ | 0 < p.2 ∧
        riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0} ∧
      ∃ p : ℝ × ℝ, 0 < p.2 ∧
        riccatiHypDenom lam mu C D (conformableWaveCoord k α p.1 p.2) ≠ 0 := by
  obtain ⟨ε, hden, _⟩ := exists_riccatiHypBipoleDom (lam := lam) (mu := mu) (D := D) hneg hC
  exact ⟨isOpen_wave_preimage (isOpen_riccatiHypDom lam mu C D) k α,
    exists_wave_mem_of_exists (⟨ε, hden⟩ : ∃ ε, ε ∈ {ε | riccatiHypDenom lam mu C D ε ≠ 0}) k α⟩

/-- Openness and nonemptiness of the rational domain (`u₃, u₆, u₁₁, u₁₆`). -/
theorem isOpen_and_nonempty_boussinesqRatDom {α k C D : ℝ} (hCD : C ≠ 0 ∨ D ≠ 0) :
    IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ C * conformableWaveCoord k α p.1 p.2 + D ≠ 0} ∧
      ∃ p : ℝ × ℝ, 0 < p.2 ∧ C * conformableWaveCoord k α p.1 p.2 + D ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_riccatiRatDom hCD
  exact ⟨isOpen_wave_preimage (isOpen_riccatiRatDom C D) k α,
    exists_wave_mem_of_exists (⟨ε, hε⟩ : ∃ ε, ε ∈ {ε | C * ε + D ≠ 0}) k α⟩

private lemma one_sub_sqrt_three_div_two_ne_zero : (1 - Real.sqrt 3) / 2 ≠ 0 := by
  intro h0; have hsq := congrArg (fun x : ℝ ↦ x ^ 2) (by linarith : Real.sqrt 3 = 1)
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

private lemma one_add_div_one_sub_sqrt_three_sq_ne_one :
    (((1 + Real.sqrt 3) / 2) / ((1 - Real.sqrt 3) / 2)) ^ 2 ≠ 1 := by
  intro hsq; rw [div_pow] at hsq
  have hnum_eq : ((1 + Real.sqrt 3) / 2) ^ 2 = ((1 - Real.sqrt 3) / 2) ^ 2 :=
    (div_eq_one_iff_eq (pow_ne_zero 2 one_sub_sqrt_three_div_two_ne_zero)).mp hsq
  have hpos_s3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma hyp_exp_witness_vals {lam mu : ℝ} {r : ℝ} (hr : r = Real.sqrt |mu * lam|)
    (hr_pos : 0 < r) :
    let ε₁ := Real.log 2 / (2 * r); let ε₂ := Real.log 3 / (2 * r)
    riccatiHypDenom lam mu 1 1 ε₁ = 1 ∧ riccatiHypNum lam mu 1 1 ε₁ = 3 ∧
      riccatiHypDenom lam mu 1 1 ε₂ = 2 ∧ riccatiHypNum lam mu 1 1 ε₂ = 4 := by
  have h2r : 2 * r ≠ 0 := by positivity
  have hexp (c : ℝ) (hc : 0 < c) :
      Real.exp (2 * Real.sqrt |mu * lam| * (Real.log c / (2 * r))) = c := by
    rw [← hr, show 2 * r * (Real.log c / (2 * r)) = Real.log c by field_simp [h2r]]
    exact Real.exp_log hc
  simp only [riccatiHypDenom_eq_exp, riccatiHypNum_eq_exp, one_mul,
    hexp 2 (by norm_num), hexp 3 (by norm_num)]; norm_num

private lemma trig_pi_div_three_vals {lam mu r : ℝ} (hr : r = Real.sqrt (mu * lam))
    (hr_pos : 0 < r) :
    riccatiTrigDenom lam mu 1 1 ((Real.pi / 3) / r) = (1 - Real.sqrt 3) / 2 ∧
      riccatiTrigNum lam mu 1 1 ((Real.pi / 3) / r) = (1 + Real.sqrt 3) / 2 := by
  have hrq : Real.sqrt (mu * lam) * ((Real.pi / 3) / r) = Real.pi / 3 := by
    rw [← hr, mul_div_cancel₀ _ hr_pos.ne']
  simp only [riccatiTrigDenom_apply, riccatiTrigNum_apply, one_mul, hrq,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  exact ⟨by ring, by ring⟩

/-- **Figure 1(a) witness**: at `α = 1/2, λ = 1, μ = 1, C = 1, D = 1`, `u₄` (with `k = √5`)
solves the conformable Boussinesq PDE on a nonempty open domain and is non-constant. -/
theorem boussinesq_fig1a_witness :
    let Ω : Set (ℝ × ℝ) := {p | 0 < p.2 ∧
      riccatiTrigDenom 1 1 1 1 (conformableWaveCoord (Real.sqrt 5) (1 / 2) p.1 p.2) ≠ 0}
    let u := boussinesqSol4 (1 / 2) 1 1 (Real.sqrt 5) 1 1
    IsOpen Ω ∧ Ω.Nonempty ∧ IsConformableBoussinesqSolOn (1 / 2) u Ω ∧
      ∃ p ∈ Ω, ∃ q ∈ Ω, u p.1 p.2 ≠ u q.1 q.2 := by
  dsimp only
  have hα : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hk : Real.sqrt 5 = -Real.sqrt (4 * 1 * 1 + 1) ∨
      Real.sqrt 5 = Real.sqrt (4 * 1 * 1 + 1) := Or.inr (by norm_num)
  obtain ⟨hopen, hne⟩ := isOpen_and_nonempty_boussinesqTrigDom (α := 1 / 2) (k := Real.sqrt 5)
    (C := 1) (D := 1) (by norm_num : (0 : ℝ) < 1 * 1) (Or.inl one_ne_zero)
  have hpde := isConformableBoussinesqSolOn_boussinesqSol4 (C := 1) (D := 1) hα (by norm_num) hk
  let p : ℝ × ℝ := (-2 * Real.sqrt 5, 1); let q : ℝ × ℝ := (Real.pi / 3 - 2 * Real.sqrt 5, 1)
  have hξp : conformableWaveCoord (Real.sqrt 5) (1 / 2) p.1 p.2 = 0 := by
    simp [p, conformableWaveCoord_apply]; ring
  have hξq : conformableWaveCoord (Real.sqrt 5) (1 / 2) q.1 q.2 = Real.pi / 3 := by
    simp [q, conformableWaveCoord_apply]; ring
  obtain ⟨hdenq, hnumq⟩ := trig_pi_div_three_vals (lam := 1) (mu := 1) (r := 1)
    (by norm_num) zero_lt_one
  rw [div_one] at hdenq hnumq
  refine ⟨hopen, hne, hpde, p, ⟨zero_lt_one, by rw [hξp]; simp [riccatiTrigDenom_apply]⟩,
    q, ⟨zero_lt_one, by rw [hξq, hdenq]; exact one_sub_sqrt_three_div_two_ne_zero⟩, ?_⟩
  rw [boussinesqSol4_apply, boussinesqSol4_apply, hξp, hξq]
  simp only [riccatiTrigRatio_apply, hnumq, hdenq, riccatiTrigNum_apply, riccatiTrigDenom_apply,
    mul_zero, mul_one, Real.cos_zero, Real.sin_zero, add_zero, sub_zero, div_one, Real.sqrt_one]
  intro heq; exact one_add_div_one_sub_sqrt_three_sq_ne_one (by linarith)

/-- **Figure 1(b) witness**: at `α = 1/2, λ = 1/2, μ = -3/10, C = 1, D = 1`, `u₅` (with
`k = √(2/5)`) solves the conformable Boussinesq PDE on a nonempty open domain and is non-constant.
-/
theorem boussinesq_fig1b_witness :
    let lam : ℝ := 1 / 2; let mu : ℝ := -3 / 10; let k : ℝ := Real.sqrt (4 * lam * mu + 1)
    let Ω : Set (ℝ × ℝ) := {p | 0 < p.2 ∧
      riccatiHypDenom lam mu 1 1 (conformableWaveCoord k (1 / 2) p.1 p.2) ≠ 0}
    let u := boussinesqSol5 (1 / 2) lam mu k 1 1
    IsOpen Ω ∧ Ω.Nonempty ∧ IsConformableBoussinesqSolOn (1 / 2) u Ω ∧
      ∃ p ∈ Ω, ∃ q ∈ Ω, u p.1 p.2 ≠ u q.1 q.2 := by
  dsimp only
  let lam : ℝ := 1 / 2; let mu : ℝ := -3 / 10; let k : ℝ := Real.sqrt (4 * lam * mu + 1)
  have hα : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hneg : lam * mu < 0 := by norm_num [lam, mu]
  have hr : 0 ≤ 4 * lam * mu + 1 := by norm_num [lam, mu]
  obtain ⟨hopen, hne⟩ := isOpen_and_nonempty_boussinesqHypDom (α := 1 / 2) (k := k)
    (D := 1) hneg one_ne_zero
  have hpde := isConformableBoussinesqSolOn_boussinesqSol5 (C := 1) (D := 1) hα hneg hr (Or.inr rfl)
  let r : ℝ := Real.sqrt |mu * lam|
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (abs_pos.mpr (by norm_num [lam, mu]))
  let ε₁ := Real.log 2 / (2 * r); let ε₂ := Real.log 3 / (2 * r)
  let p : ℝ × ℝ := (ε₁ - k * ((1 : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)), 1)
  let q : ℝ × ℝ := (ε₂ - k * ((1 : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)), 1)
  have hξp : conformableWaveCoord k (1 / 2) p.1 p.2 = ε₁ := by simp [p, conformableWaveCoord_apply]
  have hξq : conformableWaveCoord k (1 / 2) q.1 q.2 = ε₂ := by simp [q, conformableWaveCoord_apply]
  obtain ⟨hdenp, hnump, hdenq, hnumq⟩ := hyp_exp_witness_vals (lam := lam) (mu := mu) rfl hr_pos
  refine ⟨hopen, hne, hpde, p, ⟨zero_lt_one, by rw [hξp, hdenp]; exact one_ne_zero⟩,
    q, ⟨zero_lt_one, by rw [hξq, hdenq]; exact two_ne_zero⟩, ?_⟩
  rw [boussinesqSol5_apply, boussinesqSol5_apply, hξp, hξq]
  simp only [riccatiHypRatio_apply]; rw [hnump, hdenp, hnumq, hdenq]
  intro heq
  have hr2 : r ^ 2 = 3 / 20 := by
    rw [show r ^ 2 = |mu * lam| from Real.sq_sqrt (abs_nonneg _)]; norm_num [lam, mu]
  have heq' : 6 * lam ^ 2 * ((-(r / lam) * (3 / 1)) ^ 2 - (-(r / lam) * (4 / 2)) ^ 2) = 0 := by
    change 6 * lam * mu + 6 * lam ^ 2 * (-(r / lam) * (3 / 1)) ^ 2 =
        6 * lam * mu + 6 * lam ^ 2 * (-(r / lam) * (4 / 2)) ^ 2 at heq; linarith
  have hdiff : (-(r / lam) * (3 / 1)) ^ 2 - (-(r / lam) * (4 / 2)) ^ 2 = 5 * r ^ 2 / lam ^ 2 := by
    ring
  rw [hdiff, hr2] at heq'; norm_num [lam] at heq'

/-- **Figure 1(c) witness**: at `α = 1/2, C = 1, D = 1`, `u₆` (with `k = 1`) solves the
conformable Boussinesq PDE on a nonempty open domain and is non-constant. -/
theorem boussinesq_fig1c_witness :
    let Ω : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ 1 * conformableWaveCoord 1 (1 / 2) p.1 p.2 + 1 ≠ 0}
    let u := boussinesqSol6 (1 / 2) 1 1 1
    IsOpen Ω ∧ Ω.Nonempty ∧ IsConformableBoussinesqSolOn (1 / 2) u Ω ∧
      ∃ p ∈ Ω, ∃ q ∈ Ω, u p.1 p.2 ≠ u q.1 q.2 := by
  dsimp only
  have hα : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hopen, hne⟩ := isOpen_and_nonempty_boussinesqRatDom (α := 1 / 2) (k := 1)
    (C := 1) (D := 1) (Or.inl one_ne_zero)
  have hpde := isConformableBoussinesqSolOn_boussinesqSol6 (C := 1) (D := 1) hα (Or.inr rfl)
  let p : ℝ × ℝ := (-2, 1); let q : ℝ × ℝ := (-1, 1)
  have hξp : conformableWaveCoord 1 (1 / 2) p.1 p.2 = 0 := by simp [p, conformableWaveCoord_apply]
  have hξq : conformableWaveCoord 1 (1 / 2) q.1 q.2 = 1 := by
    simp [q, conformableWaveCoord_apply]; ring
  refine ⟨hopen, hne, hpde, p, ⟨zero_lt_one, by rw [hξp]; norm_num⟩,
    q, ⟨zero_lt_one, by rw [hξq]; norm_num⟩, ?_⟩
  rw [boussinesqSol6_apply, boussinesqSol6_apply, hξp, hξq]; norm_num

/-- Non-vacuity and non-constancy witness for `u₂` at `α = 1/2, λ = 1/5, μ = -1/20`. -/
theorem boussinesqSol2_nonvacuous_witness :
    let lam : ℝ := 1 / 5; let mu : ℝ := -1 / 20; let k : ℝ := Real.sqrt (16 * lam * mu + 1)
    let Ω : Set (ℝ × ℝ) := {p | 0 < p.2 ∧
      riccatiHypDenom lam mu 1 1 (conformableWaveCoord k (1 / 2) p.1 p.2) ≠ 0 ∧
      riccatiHypNum lam mu 1 1 (conformableWaveCoord k (1 / 2) p.1 p.2) ≠ 0}
    let u := boussinesqSol2 (1 / 2) lam mu k 1 1
    IsOpen Ω ∧ Ω.Nonempty ∧ IsConformableBoussinesqSolOn (1 / 2) u Ω ∧
      ∃ p ∈ Ω, ∃ q ∈ Ω, u p.1 p.2 ≠ u q.1 q.2 := by
  dsimp only
  let lam : ℝ := 1 / 5; let mu : ℝ := -1 / 20; let k : ℝ := Real.sqrt (16 * lam * mu + 1)
  have hα : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hneg : lam * mu < 0 := by norm_num [lam, mu]
  have hr : 0 ≤ 16 * lam * mu + 1 := by norm_num [lam, mu]
  obtain ⟨hopen, hne⟩ := isOpen_and_nonempty_boussinesqHypBipoleDom (α := 1 / 2) (k := k)
    (D := 1) hneg one_ne_zero
  have hpde := isConformableBoussinesqSolOn_boussinesqSol2 (C := 1) (D := 1) hα hneg hr (Or.inr rfl)
  let r : ℝ := Real.sqrt |mu * lam|
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (abs_pos.mpr (by norm_num [lam, mu]))
  let ε₁ := Real.log 2 / (2 * r); let ε₂ := Real.log 3 / (2 * r)
  let p : ℝ × ℝ := (ε₁ - k * ((1 : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)), 1)
  let q : ℝ × ℝ := (ε₂ - k * ((1 : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)), 1)
  have hξp : conformableWaveCoord k (1 / 2) p.1 p.2 = ε₁ := by simp [p, conformableWaveCoord_apply]
  have hξq : conformableWaveCoord k (1 / 2) q.1 q.2 = ε₂ := by simp [q, conformableWaveCoord_apply]
  obtain ⟨hdenp, hnump, hdenq, hnumq⟩ := hyp_exp_witness_vals (lam := lam) (mu := mu) rfl hr_pos
  refine ⟨hopen, hne, hpde, p, ⟨zero_lt_one, by rw [hξp, hdenp]; norm_num,
    by rw [hξp, hnump]; norm_num⟩,
    q, ⟨zero_lt_one, by rw [hξq, hdenq]; norm_num, by rw [hξq, hnumq]; norm_num⟩, ?_⟩
  rw [boussinesqSol2_apply, boussinesqSol2_apply, hξp, hξq]
  simp only [riccatiHypRatio_apply, zpow_neg_two_eq_inv_sq]; rw [hnump, hdenp, hnumq, hdenq]
  have hsub : Real.sqrt |(-1 / 20 : ℝ) * (1 / 5)| = 1 / 10 := by
    rw [show |(-1 / 20 : ℝ) * (1 / 5)| = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsub]; norm_num

/-- Non-vacuity and non-constancy witness for `u₉` at `α = 1/2, λ = 1/5, μ = 1/2`. -/
theorem boussinesqSol9_nonvacuous_witness :
    let lam : ℝ := 1 / 5; let mu : ℝ := 1 / 2; let k : ℝ := Real.sqrt (1 - 4 * lam * mu)
    let Ω : Set (ℝ × ℝ) := {p | 0 < p.2 ∧
      riccatiTrigDenom lam mu 1 1 (conformableWaveCoord k (1 / 2) p.1 p.2) ≠ 0}
    let u := boussinesqSol9 (1 / 2) lam mu k 1 1
    IsOpen Ω ∧ Ω.Nonempty ∧ IsConformableBoussinesqSolOn (1 / 2) u Ω ∧
      ∃ p ∈ Ω, ∃ q ∈ Ω, u p.1 p.2 ≠ u q.1 q.2 := by
  dsimp only
  let lam : ℝ := 1 / 5; let mu : ℝ := 1 / 2; let k : ℝ := Real.sqrt (1 - 4 * lam * mu)
  have hα : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hr : 0 ≤ 1 - 4 * lam * mu := by norm_num [lam, mu]
  obtain ⟨hopen, hne⟩ := isOpen_and_nonempty_boussinesqTrigDom (α := 1 / 2) (lam := lam)
    (mu := mu) (k := k) (C := 1) (D := 1) (by norm_num [lam, mu]) (Or.inl one_ne_zero)
  have hpde :=
    isConformableBoussinesqSolOn_boussinesqSol9 (C := 1) (D := 1) hα (by norm_num) hr (Or.inr rfl)
  let r : ℝ := Real.sqrt (mu * lam)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num [lam, mu])
  let p : ℝ × ℝ := (-k * ((1 : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)), 1)
  let q : ℝ × ℝ := ((Real.pi / 3) / r - k * ((1 : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)), 1)
  have hξp : conformableWaveCoord k (1 / 2) p.1 p.2 = 0 := by simp [p, conformableWaveCoord_apply]
  have hξq : conformableWaveCoord k (1 / 2) q.1 q.2 = (Real.pi / 3) / r := by
    simp [q, conformableWaveCoord_apply]
  obtain ⟨hdenq, hnumq⟩ := trig_pi_div_three_vals (lam := lam) (mu := mu) rfl hr_pos
  refine ⟨hopen, hne, hpde, p, ⟨zero_lt_one, by rw [hξp]; simp [riccatiTrigDenom_apply]⟩,
    q, ⟨zero_lt_one, by rw [hξq, hdenq]; exact one_sub_sqrt_three_div_two_ne_zero⟩, ?_⟩
  rw [boussinesqSol9_apply, boussinesqSol9_apply, hξp, hξq]
  simp only [riccatiTrigRatio_apply]; rw [hnumq, hdenq]
  simp only [riccatiTrigNum_apply, riccatiTrigDenom_apply, mul_zero, mul_one,
    Real.cos_zero, Real.sin_zero, add_zero, sub_zero, div_one]
  have hsq : Real.sqrt ((1 / 2 : ℝ) / (1 / 5)) ^ 2 = 5 / 2 := by
    rw [show (1 / 2 : ℝ) / (1 / 5) = 5 / 2 by norm_num, Real.sq_sqrt (by norm_num)]
  have hsq' : Real.sqrt (5 / 2 : ℝ) ^ 2 = 5 / 2 := Real.sq_sqrt (by norm_num)
  intro heq
  have heq' : (6 * (1 / 5 : ℝ) ^ 2 * (5 / 2)) * 1 = (6 * (1 / 5 : ℝ) ^ 2 * (5 / 2)) *
      (((1 + Real.sqrt 3) / 2) / ((1 - Real.sqrt 3) / 2)) ^ 2 := by
    have hrhs : 2 * (1 / 5 : ℝ) * (1 / 2) +
        6 * (1 / 5 : ℝ) ^ 2 * (Real.sqrt ((1 / 2) / (1 / 5)) *
          (((1 + Real.sqrt 3) / 2) / ((1 - Real.sqrt 3) / 2))) ^ 2 =
        2 * (1 / 5 : ℝ) * (1 / 2) + (6 * (1 / 5 : ℝ) ^ 2 * (5 / 2)) *
          (((1 + Real.sqrt 3) / 2) / ((1 - Real.sqrt 3) / 2)) ^ 2 := by
      rw [show (1 / 2 : ℝ) / (1 / 5) = 5 / 2 by norm_num]; linear_combination
        6 * (1 / 5 : ℝ) ^ 2 * (((1 + Real.sqrt 3) / 2) / ((1 - Real.sqrt 3) / 2)) ^ 2 * hsq'
    have hlhs : 2 * (1 / 5 : ℝ) * (1 / 2) +
        6 * (1 / 5 : ℝ) ^ 2 * Real.sqrt ((1 / 2) / (1 / 5)) ^ 2 =
        2 * (1 / 5 : ℝ) * (1 / 2) + (6 * (1 / 5 : ℝ) ^ 2 * (5 / 2)) * 1 := by
      rw [hsq]; ring
    linarith [heq, hrhs, hlhs]
  exact one_add_div_one_sub_sqrt_three_sq_ne_one
    ((mul_left_cancel₀ (by norm_num : (6 * (1 / 5 : ℝ) ^ 2 * (5 / 2)) ≠ 0) heq').symm)

/-- Non-vacuity and non-constancy witness for `u₁₄` at `α = 1/2, λ = 1/10, μ = 3/10`. -/
theorem boussinesqSol14_nonvacuous_witness :
    let lam : ℝ := 1 / 10; let mu : ℝ := 3 / 10; let k : ℝ := Real.sqrt (1 - 16 * lam * mu)
    let Ω : Set (ℝ × ℝ) := {p | 0 < p.2 ∧
      riccatiTrigDenom lam mu 1 1 (conformableWaveCoord k (1 / 2) p.1 p.2) ≠ 0 ∧
      riccatiTrigNum lam mu 1 1 (conformableWaveCoord k (1 / 2) p.1 p.2) ≠ 0}
    let u := boussinesqSol14 (1 / 2) lam mu k 1 1
    IsOpen Ω ∧ Ω.Nonempty ∧ IsConformableBoussinesqSolOn (1 / 2) u Ω ∧
      ∃ p ∈ Ω, ∃ q ∈ Ω, u p.1 p.2 ≠ u q.1 q.2 := by
  dsimp only
  let lam : ℝ := 1 / 10; let mu : ℝ := 3 / 10; let k : ℝ := Real.sqrt (1 - 16 * lam * mu)
  have hα : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hr : 0 ≤ 1 - 16 * lam * mu := by norm_num [lam, mu]
  obtain ⟨hopen, hne⟩ := isOpen_and_nonempty_boussinesqTrigBipoleDom (α := 1 / 2) (lam := lam)
    (mu := mu) (k := k) (C := 1) (D := 1) (by norm_num [lam, mu]) (Or.inl one_ne_zero)
  have hpde :=
    isConformableBoussinesqSolOn_boussinesqSol14 (C := 1) (D := 1) hα (by norm_num) hr (Or.inr rfl)
  let r : ℝ := Real.sqrt (mu * lam)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num [lam, mu])
  let p : ℝ × ℝ := (-k * ((1 : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)), 1)
  let q : ℝ × ℝ := ((Real.pi / 3) / r - k * ((1 : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)), 1)
  have hξp : conformableWaveCoord k (1 / 2) p.1 p.2 = 0 := by simp [p, conformableWaveCoord_apply]
  have hξq : conformableWaveCoord k (1 / 2) q.1 q.2 = (Real.pi / 3) / r := by
    simp [q, conformableWaveCoord_apply]
  obtain ⟨hdenq, hnumq⟩ := trig_pi_div_three_vals (lam := lam) (mu := mu) rfl hr_pos
  have hnumq_ne : (1 + Real.sqrt 3) / 2 ≠ 0 := by positivity
  refine ⟨hopen, hne, hpde, p,
    ⟨zero_lt_one, by rw [hξp]; simp [riccatiTrigDenom_apply],
      by rw [hξp]; simp [riccatiTrigNum_apply]⟩,
    q, ⟨zero_lt_one, by rw [hξq, hdenq]; exact one_sub_sqrt_three_div_two_ne_zero,
      by rw [hξq, hnumq]; exact hnumq_ne⟩, ?_⟩
  rw [boussinesqSol14_apply, boussinesqSol14_apply, hξp, hξq]
  simp only [riccatiTrigRatio_apply, zpow_neg_two_eq_inv_sq]; rw [hnumq, hdenq]
  simp only [riccatiTrigNum_apply, riccatiTrigDenom_apply, mul_zero, mul_one,
    Real.cos_zero, Real.sin_zero, add_zero, sub_zero, div_one]
  have hrat : Real.sqrt ((3 / 10 : ℝ) / (1 / 10)) = Real.sqrt 3 := by norm_num
  have hrat_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq_val : ((1 + Real.sqrt 3) / 2) / ((1 - Real.sqrt 3) / 2) = -2 - Real.sqrt 3 :=
    div_eq_of_eq_mul one_sub_sqrt_three_div_two_ne_zero (by nlinarith [hrat_sq])
  rw [hrat, hq_val]; intro heq
  have hsimp : (Real.sqrt 3 * (-2 - Real.sqrt 3)) ^ 2 = 21 + 12 * Real.sqrt 3 := by
    nlinarith [hrat_sq]
  have hpos_21 : 0 < 21 + 12 * Real.sqrt 3 := by positivity
  have hinv_eq : (21 + 12 * Real.sqrt 3)⁻¹ = (21 - 12 * Real.sqrt 3) / 9 := by
    field_simp [hpos_21.ne']; nlinarith [hrat_sq]
  rw [hrat_sq, hsimp, hinv_eq] at heq
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num); linarith

end Papers.arxiv_2104_14499

end

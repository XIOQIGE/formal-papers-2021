module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Lucía López-Somoza,
   Mouhcine Yousfi, "Green's function related to a n order linear differential equation coupled
   to arbitrary linear non local boundary conditions", arXiv:2107.05006v1,
   https://arxiv.org/abs/2107.05006. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.TwoPointBVP.Green
public import Papers.arxiv_2107_05006.PeriodicGreen
public import Papers.arxiv_2107_05006.RieszFubini

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# ODE and Boundary-Value Bridge for the Perturbed First-Order Periodic Problem

This module connects the explicit Green's function formulas in
`Papers.arxiv_2107_05006.PeriodicGreen` to the canonical differential operator, boundary
condition, fundamental boundary basis, and two-point Green's function carriers in
`PaperLib.Analysis.ODE.TwoPointBVP.Basic` and `PaperLib.Analysis.ODE.TwoPointBVP.Green`
and the Riesz–Markov integral functional machinery in `Papers.arxiv_2107_05006.RieszFubini`.

For the perturbed first-order periodic boundary value problem
$$u'(t) + M u(t) = \sigma(t), \quad t \in [0, 1], \qquad
  u(0) - u(1) = \delta \int_0^1 u(s)\, ds,$$
we establish under standard Lean axioms:
1. Identification of the canonical operator `periodicOp`, periodic boundary functional
   `periodicBC`, integral nonlocal functional `periodicIntegralFunctional`, and solution predicate
   `IsPeriodicNonlocalSol`.
2. Characterization of the unique homogeneous two-point eigenvalue $M = 0$
   (`homBVPUnique_periodic_iff`) and the full nonlocal spectrum
   $\Lambda_{M\delta} = \{(M, M) \mid M \in \mathbb{R}\}$ (`periodicSpectrum_iff`).
3. Identification of `ODE.omegaBasis` with `omegaPeriodic` and `ODE.twoPointGreen` with
   `greenHomPeriodic` for $M \neq 0$, equivalence of the abstract nonresonance condition with
   $\delta \neq M$, equality of the abstract rank-one perturbation formula with `greenPeriodic`,
   invariance of the Green integral under left- vs. right-continuous diagonal conventions, and
   unique solvability for $M \neq 0$, $\delta \neq M$.
4. Unique solvability via `greenPeriodicZero` in the degenerate eigenvalue case $M = 0$,
   $\delta \neq 0$, yielding the complete solvability criterion $\delta \neq M$
   (`existsUnique_periodicNonlocalSol_iff`).
5. The boundary-value reflection proof via $v(t) = u(1 - t)$ (`isPeriodicNonlocalSol_reflect`),
   deducing off-diagonal kernel antisymmetry $G(t, s, \delta, M) = -G(1 - t, 1 - s, -\delta, -M)$
   for both `greenPeriodic` (`greenPeriodic_symm_of_bvp`) and `greenPeriodicZero`
   (`greenPeriodicZero_symm_of_bvp`) directly from BVP uniqueness and a bump-function
   calculus-of-variations argument.
6. Sufficiency versus non-necessity of the abstract comparison hypotheses when $M > 0$
   (`periodic_comparison_sufficient_not_necessary`).

## Source correspondence

Formalizes the BVP-level results of Section 3 of Alberto Cabada, Lucía López-Somoza, and
Mouhcine Yousfi, *Green's function related to a $n$ order linear differential equation coupled to
arbitrary linear non local boundary conditions* (`arXiv:2107.05006v1`), including equations
`\eqref{e-per}`, `\eqref{16}`, `\eqref{e-gM}`, `\eqref{34}`, `\eqref{e-G-per}`,
`\label{G-symmetric}` (`\eqref{dadah}`), the diagonal-jump remark, the $M = 0$ solvability
analysis, and the Section 3 verification of the nonresonance and `\label{c-comparison}` remarks.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 3 constant-sign notes.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2107_05006

/-! ### 1. Canonical First-Order Periodic Operator, Boundary Condition, and Integral Functional -/

/-- Canonical monic first-order differential operator $L_1 u = u'$ on $[0, 1]$, so that
$(L_1 + M) u = u' + M u$. -/
noncomputable def periodicOp : ODE.LinearDiffOp 0 1 1 where
  hab := zero_lt_one
  hn := Nat.one_pos
  coeff := fun _ ↦ 0

/-- Definitional formula for `periodicOp`. -/
theorem periodicOp_def : periodicOp = ⟨zero_lt_one, Nat.one_pos, fun _ ↦ 0⟩ := by rfl

/-- Zero lower-order coefficient of `periodicOp`. -/
@[simp]
theorem periodicOp_coeff : periodicOp.coeff 0 = 0 := by rfl

/-- Applying `periodicOp` within a set `s` computes `derivWithin u s t`. -/
@[simp]
theorem periodicOp_applyWithin (u : ℝ → ℝ) (s : Set ℝ) (t : ℝ) :
    periodicOp.applyWithin u s t = derivWithin u s t := by
  rw [ODE.LinearDiffOp.applyWithin_def, iteratedDerivWithin_one, Fin.sum_univ_one,
    periodicOp_coeff]
  simp

/-- Global evaluation of `periodicOp` computes `deriv u t`. -/
@[simp]
theorem periodicOp_apply (u : ℝ → ℝ) (t : ℝ) : periodicOp.apply u t = deriv u t := by
  rw [ODE.LinearDiffOp.apply_def, iteratedDeriv_one, Fin.sum_univ_one, periodicOp_coeff]
  simp

/-- Canonical periodic two-point boundary functional $B_1(u) = u(0) - u(1)$ on $[0, 1]$. -/
noncomputable def periodicBC : ODE.TwoPointBC 0 1 1 where
  alpha := fun _ _ ↦ 1
  beta := fun _ _ ↦ -1

/-- Definitional formula for `periodicBC`. -/
theorem periodicBC_def : periodicBC = ⟨fun _ _ ↦ 1, fun _ _ ↦ -1⟩ := by rfl

/-- Left endpoint weight of `periodicBC`. -/
@[simp]
theorem periodicBC_alpha : periodicBC.alpha 0 0 = 1 := by rfl

/-- Right endpoint weight of `periodicBC`. -/
@[simp]
theorem periodicBC_beta : periodicBC.beta 0 0 = -1 := by rfl

/-- Within-interval boundary evaluation of `periodicBC` at index `0` equals `u 0 - u 1`. -/
@[simp]
theorem periodicBC_evalWithin_zero (u : ℝ → ℝ) : periodicBC.evalWithin u 0 = u 0 - u 1 := by
  rw [ODE.TwoPointBC.evalWithin_apply, Fin.sum_univ_one]
  simp [sub_eq_add_neg]

/-- Global boundary evaluation of `periodicBC` at index `0` equals `u 0 - u 1`. -/
@[simp]
theorem periodicBC_eval_zero (u : ℝ → ℝ) : periodicBC.eval u 0 = u 0 - u 1 := by
  rw [ODE.TwoPointBC.eval_apply, Fin.sum_univ_one]
  simp [sub_eq_add_neg]

/-- Continuous linear integral functional $C(u) = \int_0^1 u(s)\, ds$ on
$C([0, 1], \mathbb{R})$. -/
noncomputable def periodicIntegralFunctional : StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
  integralNonlocalFunctional (a := 0) (b := 1) (c := 0) (d := 1) le_rfl zero_le_one le_rfl 1

/-- Definitional formula for `periodicIntegralFunctional`. -/
theorem periodicIntegralFunctional_def :
    periodicIntegralFunctional =
      integralNonlocalFunctional (a := 0) (b := 1) (c := 0) (d := 1)
        le_rfl zero_le_one le_rfl 1 := by rfl

/-- Pointwise evaluation formula for `periodicIntegralFunctional`. -/
@[simp]
theorem periodicIntegralFunctional_apply (u : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    periodicIntegralFunctional u =
      ∫ s in (0 : ℝ)..1, u (Set.projIcc 0 1 zero_le_one s) := by
  rw [periodicIntegralFunctional_def, integralNonlocalFunctional_apply]
  simp

/-- Evaluating `periodicIntegralFunctional` on `restrictCont hu` recovers $\int_0^1 u(s)\, ds$. -/
theorem periodicIntegralFunctional_restrictCont {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 1)) :
    periodicIntegralFunctional (restrictCont hu) = ∫ s in (0 : ℝ)..1, u s := by
  rw [periodicIntegralFunctional_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  rw [Set.projIcc_of_mem zero_le_one hs, restrictCont_apply]

/-- Explicit integral formula for `rieszEval periodicIntegralFunctional` on bounded measurable
functions on $[0, 1]$. -/
theorem rieszEval_periodicIntegralFunctional {f : Set.Icc (0 : ℝ) 1 → ℝ}
    (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) :
    rieszEval periodicIntegralFunctional f =
      ∫ s in (0 : ℝ)..1, f (Set.projIcc 0 1 zero_le_one s) := by
  rw [periodicIntegralFunctional_def,
    rieszEval_integralNonlocalFunctional le_rfl zero_le_one le_rfl 1 hf hbdd]
  simp

/-- Classical $C^1([0, 1])$ solution predicate for the perturbed first-order periodic problem
$u'(t) + M u(t) = \sigma(t)$ ($t \in [0, 1]$), $u(0) - u(1) = \delta \int_0^1 u(s)\, ds$. -/
def IsPeriodicNonlocalSol (M δ : ℝ) (σ : C(Set.Icc (0 : ℝ) 1, ℝ)) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (Set.Icc 0 1) ∧
    (∀ t, (ht : t ∈ Set.Icc (0 : ℝ) 1) →
      derivWithin u (Set.Icc 0 1) t + M * u t = σ ⟨t, ht⟩) ∧
    u 0 - u 1 = δ * ∫ s in (0 : ℝ)..1, u s

/-- Definitional characterization of `IsPeriodicNonlocalSol`. -/
theorem isPeriodicNonlocalSol_def (M δ : ℝ) (σ : C(Set.Icc (0 : ℝ) 1, ℝ)) (u : ℝ → ℝ) :
    IsPeriodicNonlocalSol M δ σ u ↔
      ContDiffOn ℝ 1 u (Set.Icc 0 1) ∧
        (∀ t, (ht : t ∈ Set.Icc (0 : ℝ) 1) →
          derivWithin u (Set.Icc 0 1) t + M * u t = σ ⟨t, ht⟩) ∧
        u 0 - u 1 = δ * ∫ s in (0 : ℝ)..1, u s := by rfl

/-- Equivalence between `IsPeriodicNonlocalSol` and `ODE.IsLinearBVPSol` coupled to
`periodicIntegralFunctional`. -/
@[simp]
theorem isPeriodicNonlocalSol_iff_isLinearBVPSol (M δ : ℝ) (σ : C(Set.Icc (0 : ℝ) 1, ℝ))
    (u : ℝ → ℝ) :
    IsPeriodicNonlocalSol M δ σ u ↔
      ∃ hu : ContDiffOn ℝ 1 u (Set.Icc 0 1),
        ODE.IsLinearBVPSol periodicOp M periodicBC σ
          (fun _ ↦ δ * periodicIntegralFunctional (restrictCont hu.continuousOn)) u := by
  rw [isPeriodicNonlocalSol_def]
  constructor
  · rintro ⟨hu, hode, hbc⟩
    refine ⟨hu, (ODE.isLinearBVPSol_def _ _ _ _ _ _).mpr
      ⟨hu, fun t ht ↦ by simpa using hode t ht, funext fun i ↦ ?_⟩⟩
    rw [Fin.eq_zero i, periodicBC_evalWithin_zero,
      periodicIntegralFunctional_restrictCont hu.continuousOn, hbc]
  · rintro ⟨hu, hsol⟩
    rcases (ODE.isLinearBVPSol_def _ _ _ _ _ _).mp hsol with ⟨_, hode, hbc⟩
    have hbc0 := congrFun hbc 0
    rw [periodicBC_evalWithin_zero,
      periodicIntegralFunctional_restrictCont hu.continuousOn] at hbc0
    exact ⟨hu, fun t ht ↦ by simpa using hode t ht, hbc0⟩

/-! ### 2. Homogeneous Eigenvalue `M = 0` and Nonlocal Spectrum `\Lambda_{M\delta}` -/

private lemma one_sub_exp_neg_ne_zero {M : ℝ} (hM : M ≠ 0) : 1 - Real.exp (-M) ≠ 0 := by
  intro h
  have h1 : Real.exp (-M) = 1 := by linarith
  rw [Real.exp_eq_one_iff] at h1
  exact hM (neg_eq_zero.mp h1)

private lemma eqOn_periodicNonlocalSol {M δ : ℝ} {σ : C(Set.Icc (0 : ℝ) 1, ℝ)} {u v : ℝ → ℝ}
    (hu : IsPeriodicNonlocalSol M δ σ u) (huv : Set.EqOn u v (Set.Icc 0 1)) :
    IsPeriodicNonlocalSol M δ σ v := by
  rw [isPeriodicNonlocalSol_def] at hu ⊢
  rcases hu with ⟨hcd, hode, hbc⟩
  refine ⟨hcd.congr huv.symm, fun t ht ↦ ?_, ?_⟩
  · rw [← derivWithin_congr huv (huv ht), ← huv ht]
    exact hode t ht
  · have hint : (∫ s in (0 : ℝ)..1, u s) = ∫ s in (0 : ℝ)..1, v s :=
      intervalIntegral.integral_congr fun s hs ↦ huv (by rwa [Set.uIcc_of_le zero_le_one] at hs)
    rw [← huv ⟨le_rfl, zero_le_one⟩, ← huv ⟨zero_le_one, le_rfl⟩, ← hint]
    exact hbc

private lemma isPeriodicNonlocalSol_sub {M δ : ℝ} {σ : C(Set.Icc (0 : ℝ) 1, ℝ)} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsPeriodicNonlocalSol M δ σ u₁) (hu₂ : IsPeriodicNonlocalSol M δ σ u₂) :
    IsPeriodicNonlocalSol M δ 0 (u₁ - u₂) := by
  rw [isPeriodicNonlocalSol_def] at hu₁ hu₂ ⊢
  rcases hu₁ with ⟨hcd₁, hode₁, hbc₁⟩
  rcases hu₂ with ⟨hcd₂, hode₂, hbc₂⟩
  have hdiff₁ : DifferentiableOn ℝ u₁ (Set.Icc 0 1) := hcd₁.differentiableOn one_ne_zero
  have hdiff₂ : DifferentiableOn ℝ u₂ (Set.Icc 0 1) := hcd₂.differentiableOn one_ne_zero
  refine ⟨hcd₁.sub hcd₂, fun t ht ↦ ?_, ?_⟩
  · have hd := ((hdiff₁ t ht).hasDerivWithinAt.sub
      (hdiff₂ t ht).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    change derivWithin (u₁ - u₂) (Set.Icc 0 1) t + M * (u₁ t - u₂ t) = 0
    rw [hd]
    linarith [hode₁ t ht, hode₂ t ht]
  · change (u₁ 0 - u₂ 0) - (u₁ 1 - u₂ 1) = δ * ∫ s in (0 : ℝ)..1, (u₁ s - u₂ s)
    rw [intervalIntegral.integral_sub
      (hcd₁.continuousOn.intervalIntegrable_of_Icc zero_le_one)
      (hcd₂.continuousOn.intervalIntegrable_of_Icc zero_le_one)]
    linarith

private lemma eq_mul_exp_of_hom_ode {M : ℝ} {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1))
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) 1, derivWithin u (Set.Icc 0 1) t + M * u t = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, u t = u 0 * Real.exp (-M * t) := by
  let g : ℝ → ℝ := fun t ↦ u t * Real.exp (M * t)
  have hdiff : DifferentiableOn ℝ u (Set.Icc 0 1) := hu.differentiableOn one_ne_zero
  have hu_DS : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g 0 (Set.Icc 0 1) t := by
    intro t ht
    have h2 : HasDerivWithinAt (fun x ↦ Real.exp (M * x))
        (Real.exp (M * t) * M) (Set.Icc 0 1) t :=
      ((Real.hasDerivAt_exp (M * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul M)).hasDerivWithinAt
    have hmul : HasDerivWithinAt g
        (derivWithin u (Set.Icc 0 1) t * Real.exp (M * t) + u t * (Real.exp (M * t) * M))
        (Set.Icc 0 1) t := (hdiff t ht).hasDerivWithinAt.mul h2
    have hzero : derivWithin u (Set.Icc 0 1) t * Real.exp (M * t) +
        u t * (Real.exp (M * t) * M) = 0 := by
      linear_combination hode t ht * Real.exp (M * t)
    rwa [hzero] at hmul
  intro t ht
  have hconst : g t = g 0 :=
    (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun x hx ↦ (hg_deriv x hx).differentiableWithinAt)
      (fun x hx ↦ by rw [(hg_deriv x hx).hasFDerivWithinAt.fderivWithin (hu_DS x hx)]; simp)
      ht ⟨le_rfl, zero_le_one⟩
  have hgt : u t * Real.exp (M * t) = u 0 := by simpa [g] using hconst
  calc u t = (u t * Real.exp (M * t)) * Real.exp (-M * t) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]
    _ = u 0 * Real.exp (-M * t) := by rw [hgt]

private lemma integral_exp_neg_mul {M : ℝ} (hM : M ≠ 0) :
    (∫ s in (0 : ℝ)..1, Real.exp (-M * s)) = (1 - Real.exp (-M)) / M := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ (-1 / M) * Real.exp (-M * x)) (Real.exp (-M * s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x ↦ -M * x) (-M) s := by
      simpa using (hasDerivAt_id s).const_mul (-M)
    have h2 := ((Real.hasDerivAt_exp (-M * s)).comp s h1).const_mul (-1 / M)
    exact (show (-1 / M) * (Real.exp (-M * s) * -M) = Real.exp (-M * s) by field_simp) ▸ h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s ↦ Real.exp (-M * s)).intervalIntegrable 0 1)]
  simp only [mul_one, mul_zero, Real.exp_zero]
  field_simp
  ring

/-- The homogeneous periodic problem $u' + M u = 0$, $u(0) - u(1) = 0$ on $[0, 1]$ has only the
trivial solution if and only if $M \neq 0$ ($M = 0$ is the unique homogeneous eigenvalue). -/
theorem homBVPUnique_periodic_iff (M : ℝ) :
    ODE.HomBVPUnique periodicOp M periodicBC ↔ M ≠ 0 := by
  let u₀ : Fin 1 → ℝ → ℝ := fun _ t ↦ Real.exp (-M * t)
  have hu_sol : ∀ k : Fin 1, ODE.IsHomDiffSol periodicOp M (u₀ k) := fun k ↦ by
    rw [Fin.eq_zero k]
    refine ODE.isHomDiffSol_of_contDiff (by dsimp only [u₀]; fun_prop) fun t _ ↦ ?_
    have h1 : HasDerivAt (fun x ↦ -M * x) (-M) t := by
      simpa using (hasDerivAt_id t).const_mul (-M)
    have h2 : HasDerivAt (u₀ 0) (Real.exp (-M * t) * -M) t :=
      (Real.hasDerivAt_exp (-M * t)).comp t h1
    rw [periodicOp_apply, h2.deriv]
    dsimp only [u₀]; ring
  have hu_li : LinearIndependent ℝ (fun k : Fin 1 ↦ (Set.Icc (0 : ℝ) 1).domRestrict (u₀ k)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    rw [Fin.eq_zero k]
    simpa [Fin.sum_univ_one, u₀] using congrFun hc ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  rw [ODE.homBVPUnique_iff_det_ne_zero, ← ODE.det_ne_zero_iff_of_basis periodicOp M periodicBC
    hu_sol hu_li, Matrix.det_fin_one]
  dsimp only [Matrix.of_apply, u₀]
  rw [periodicBC_evalWithin_zero]
  simp only [mul_zero, Real.exp_zero, mul_one]
  exact ⟨fun h hM ↦ h (by simp [hM]), one_sub_exp_neg_ne_zero⟩

/-- Complete characterization of the nonlocal spectrum
$\Lambda_{M\delta} = \{(M, M) \mid M \in \mathbb{R}\}$: the homogeneous nonlocal periodic problem
admits a nontrivial solution on $[0, 1]$ if and only if $\delta = M$. -/
theorem periodicSpectrum_iff (M δ : ℝ) :
    (∃ u : ℝ → ℝ, IsPeriodicNonlocalSol M δ 0 u ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, u t ≠ 0) ↔ δ = M := by
  constructor
  · rintro ⟨u, hu, t₀, ht₀, hut₀⟩
    rcases (isPeriodicNonlocalSol_def M δ 0 u).mp hu with ⟨hcd, hode, hbc⟩
    have hexp := eq_mul_exp_of_hom_ode hcd (fun t ht ↦ hode t ht)
    have hu0_ne : u 0 ≠ 0 := fun h0 ↦ hut₀ (by rw [hexp t₀ ht₀, h0, zero_mul])
    have hint_eq : (∫ s in (0 : ℝ)..1, u s) = u 0 * ∫ s in (0 : ℝ)..1, Real.exp (-M * s) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s hs ↦
        hexp s (by rwa [Set.uIcc_of_le zero_le_one] at hs)
    rw [hexp 1 ⟨zero_le_one, le_rfl⟩, mul_one, hint_eq] at hbc
    by_cases hM : M = 0
    · subst M
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, sub_self,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hbc
      exact (mul_eq_zero.mp hbc.symm).resolve_right hu0_ne
    · rw [integral_exp_neg_mul hM] at hbc
      have hprod_ne : u 0 * (1 - Real.exp (-M)) ≠ 0 :=
        mul_ne_zero hu0_ne (one_sub_exp_neg_ne_zero hM)
      have hrel : u 0 * (1 - Real.exp (-M)) * M = u 0 * (1 - Real.exp (-M)) * δ := by
        calc u 0 * (1 - Real.exp (-M)) * M = (u 0 - u 0 * Real.exp (-M)) * M := by ring
          _ = (δ * (u 0 * ((1 - Real.exp (-M)) / M))) * M := by rw [hbc]
          _ = u 0 * (1 - Real.exp (-M)) * δ := by field_simp
      exact (mul_left_cancel₀ hprod_ne hrel).symm
  · intro hδM
    subst δ
    refine ⟨fun t ↦ Real.exp (-M * t), ?_, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    rw [isPeriodicNonlocalSol_def]
    refine ⟨(by fun_prop : ContDiff ℝ 1 fun t ↦ Real.exp (-M * t)).contDiffOn, fun t ht ↦ ?_, ?_⟩
    · have h1 : HasDerivAt (fun x ↦ -M * x) (-M) t := by
        simpa using (hasDerivAt_id t).const_mul (-M)
      have h2 : HasDerivWithinAt (fun x ↦ Real.exp (-M * x)) (Real.exp (-M * t) * -M)
          (Set.Icc 0 1) t := ((Real.hasDerivAt_exp (-M * t)).comp t h1).hasDerivWithinAt
      rw [h2.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      change Real.exp (-M * t) * -M + M * Real.exp (-M * t) = 0
      ring
    · simp only [mul_zero, Real.exp_zero, mul_one]
      by_cases hM : M = 0
      · subst M; simp
      · rw [integral_exp_neg_mul hM]; field_simp

private lemma eqOn_of_ne_spectrum {M δ : ℝ} (hδM : δ ≠ M) {σ : C(Set.Icc (0 : ℝ) 1, ℝ)}
    {u₁ u₂ : ℝ → ℝ} (hu₁ : IsPeriodicNonlocalSol M δ σ u₁)
    (hu₂ : IsPeriodicNonlocalSol M δ σ u₂) : Set.EqOn u₁ u₂ (Set.Icc 0 1) := by
  intro t ht
  by_contra hne
  exact hδM ((periodicSpectrum_iff M δ).mp
    ⟨u₁ - u₂, isPeriodicNonlocalSol_sub hu₁ hu₂, t, ht, sub_ne_zero.mpr hne⟩)

/-! ### 3. Identification of `omegaBasis`, `twoPointGreen`, and Perturbed Green's Function -/

/-- For $M \neq 0$, `omegaPeriodic M` solves the canonical normalized boundary problem
$u' + M u = 0$, $u(0) - u(1) = 1$. -/
theorem isLinearBVPSol_omegaPeriodic {M : ℝ} (hM : M ≠ 0) :
    ODE.IsLinearBVPSol periodicOp M periodicBC 0 (Pi.single 0 1) (omegaPeriodic M) := by
  have hexp_ne : 1 - Real.exp (-M) ≠ 0 := one_sub_exp_neg_ne_zero hM
  have hcd : ContDiff ℝ 1 (omegaPeriodic M) := by rw [funext (omegaPeriodic_def M)]; fun_prop
  refine ODE.isLinearBVPSol_of_contDiff hcd (fun t _ ↦ ?_) ?_
  · rw [periodicOp_apply]
    have h1 : HasDerivAt (fun x ↦ -M * x) (-M) t := by
      simpa using (hasDerivAt_id t).const_mul (-M)
    have h2 :
        HasDerivAt (omegaPeriodic M) ((Real.exp (-M * t) * -M) / (1 - Real.exp (-M))) t := by
      rw [funext (omegaPeriodic_def M)]
      exact ((Real.hasDerivAt_exp (-M * t)).comp t h1).div_const (1 - Real.exp (-M))
    rw [h2.deriv, omegaPeriodic_def]
    change (Real.exp (-M * t) * -M) / (1 - Real.exp (-M)) +
      M * (Real.exp (-M * t) / (1 - Real.exp (-M))) = 0
    ring
  · ext i
    rw [Fin.eq_zero i, periodicBC_eval_zero, Pi.single_eq_same, omegaPeriodic_def,
      omegaPeriodic_def]
    simp only [mul_zero, Real.exp_zero, mul_one]
    field_simp

/-- Identification of the abstract boundary basis element
`ODE.omegaBasis periodicOp M periodicBC 0` with `omegaPeriodic M` on $[0, 1]$ when $M \neq 0$. -/
theorem omegaBasis_periodic_eq {M : ℝ} (hM : M ≠ 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ODE.omegaBasis periodicOp M periodicBC 0 t = omegaPeriodic M t := by
  have huniq : ODE.HomBVPUnique periodicOp M periodicBC := (homBVPUnique_periodic_iff M).mpr hM
  intro t ht
  exact sub_eq_zero.mp
    (huniq _ (ODE.isLinearBVPSol_sub (ODE.isLinearBVPSol_omegaBasis huniq 0)
      (isLinearBVPSol_omegaPeriodic hM)) ht)

/-- Direct verification that `greenHomPeriodic M` satisfies the abstract Green's function axioms
`ODE.IsTwoPointGreen periodicOp M periodicBC` whenever $M \neq 0$. -/
theorem isTwoPointGreen_greenHomPeriodic {M : ℝ} (hM : M ≠ 0) :
    ODE.IsTwoPointGreen periodicOp M periodicBC (greenHomPeriodic M) := by
  have hexp_ne : 1 - Real.exp (-M) ≠ 0 := one_sub_exp_neg_ne_zero hM
  set c : ℝ := 1 / (1 - Real.exp (-M))
  refine
    { continuousOn_lower := ?_
      continuousOn_upper := ?_
      continuousOn_of_two_le := fun h ↦ by omega
      contDiffOn_right := ?_
      applyWithin_right := ?_
      exists_leftBranch := ?_ }
  · refine (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      c * Real.exp (-M * (p.1 - p.2))).continuousOn.congr fun p hp ↦ ?_
    simp only [Function.uncurry, greenHomPeriodic_def, c,
      ite_eq_left_iff.mpr fun h ↦ absurd hp.2.2 h]
  · refine (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      c * Real.exp (-M * (p.1 - p.2 + 1))).continuousOn.congr fun p hp ↦ ?_
    simp only [Function.uncurry, greenHomPeriodic_def, c,
      ite_eq_right_iff.mpr fun h ↦ absurd hp.2.2 (not_lt.mpr h)]
  · intro s _
    refine (by fun_prop : ContDiff ℝ 1 fun t ↦
      c * Real.exp (-M * (t - s))).contDiffOn.congr fun t ht ↦ ?_
    simp only [greenHomPeriodic_def, c, ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h]
  · intro s hs t ht
    rw [periodicOp_applyWithin]
    let gPlus : ℝ → ℝ := fun τ ↦ c * Real.exp (-M * (τ - s))
    have heq : Set.EqOn (fun τ ↦ greenHomPeriodic M τ s) gPlus (Set.Icc s 1) := fun τ hτ ↦ by
      simp only [greenHomPeriodic_def, gPlus, c, ite_eq_left_iff.mpr fun h ↦ absurd hτ.1 h]
    have h1 : HasDerivAt (fun x ↦ -M * (x - s)) (-M) t := by
      simpa using ((hasDerivAt_id t).sub_const s).const_mul (-M)
    have hd : HasDerivAt gPlus (c * (Real.exp (-M * (t - s)) * -M)) t := by
      exact ((Real.hasDerivAt_exp (-M * (t - s))).comp t h1).const_mul c
    rw [derivWithin_congr heq (heq ht),
      hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hs.2 t ht),
      show greenHomPeriodic M t s = gPlus t from heq ht]
    dsimp only [gPlus]; ring
  · intro s hs
    let gMinus : ℝ → ℝ := fun t ↦ c * Real.exp (-M * (t - s + 1))
    refine ⟨gMinus, (by dsimp only [gMinus]; fun_prop : ContDiff ℝ 1 gMinus).contDiffOn,
      fun t ht ↦ ?_, fun t ht ↦ ?_, fun j hj ↦ by omega, ?_, fun i ↦ ?_⟩
    · simp only [greenHomPeriodic_def, gMinus, c,
        ite_eq_right_iff.mpr fun h ↦ absurd ht.2 (not_lt.mpr h)]
    · rw [periodicOp_applyWithin]
      have h1 : HasDerivAt (fun x ↦ -M * (x - s + 1)) (-M) t := by
        simpa using (((hasDerivAt_id t).sub_const s).add_const 1).const_mul (-M)
      have hd : HasDerivAt gMinus (c * (Real.exp (-M * (t - s + 1)) * -M)) t := by
        exact ((Real.hasDerivAt_exp (-M * (t - s + 1))).comp t h1).const_mul c
      rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hs.1 t ht)]
      dsimp only [gMinus]; ring
    · simp only [Nat.sub_self, iteratedDerivWithin_zero, greenHomPeriodic_def, gMinus, c,
        ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      rw [show -M * (s - s) = 0 by ring, show -M * (s - s + 1) = -M by ring, Real.exp_zero]
      field_simp
    · rw [Fin.eq_zero i, Fin.sum_univ_one]
      simp only [Fin.val_zero, iteratedDerivWithin_zero, periodicBC_alpha, periodicBC_beta,
        greenHomPeriodic_def, gMinus, c, ite_eq_left_iff.mpr fun h ↦ absurd hs.2.le h]
      ring_nf

/-- Identification of the canonical two-point Green's function
`ODE.twoPointGreen periodicOp M periodicBC` with `greenHomPeriodic M` on $[0, 1] \times [0, 1]$
when $M \neq 0$. -/
theorem twoPointGreen_periodic_eq {M : ℝ} (hM : M ≠ 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ODE.twoPointGreen periodicOp M periodicBC t s = greenHomPeriodic M t s :=
  fun t ht s hs ↦
    ((isTwoPointGreen_greenHomPeriodic hM).eqOn_twoPointGreen
      ((homBVPUnique_periodic_iff M).mpr hM) t ht s hs).symm

/-- Integral normalization $C(\omega_1) = 1 / M$ for the canonical boundary basis element when
$M \neq 0$. -/
theorem periodicIntegralFunctional_omegaBasis {M : ℝ} (hM : M ≠ 0) :
    periodicIntegralFunctional
        (restrictCont
          (ODE.contDiff_omegaBasis periodicOp M periodicBC 0).continuous.continuousOn) =
      1 / M := by
  rw [periodicIntegralFunctional_restrictCont]
  have heq : Set.EqOn (ODE.omegaBasis periodicOp M periodicBC 0)
      (fun t ↦ greenHomPeriodic M t 0) (Set.uIcc 0 1) := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    dsimp only
    rw [omegaBasis_periodic_eq hM t ht, omegaPeriodic_eq_greenHomPeriodic_zero M ht.1]
  rw [intervalIntegral.integral_congr heq]
  exact integral_greenHomPeriodic_eq hM ⟨le_rfl, zero_le_one⟩

/-- Riesz–Markov evaluation $C(g_M(\cdot, s)) = 1 / M$ for `ODE.twoPointGreen` when $M \neq 0$ and
$s \in [0, 1]$. -/
theorem rieszEval_periodic_twoPointGreen {M : ℝ} (hM : M ≠ 0) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    rieszEval periodicIntegralFunctional
        (fun τ : Set.Icc (0 : ℝ) 1 ↦ ODE.twoPointGreen periodicOp M periodicBC τ.1 s) =
      1 / M := by
  obtain ⟨C, hC⟩ := exists_bound_twoPointGreen_Icc periodicOp M periodicBC
  rw [rieszEval_periodicIntegralFunctional
    (measurable_twoPointGreen_left periodicOp M periodicBC s) ⟨C, fun τ ↦ hC τ ⟨s, hs⟩⟩]
  have heq : Set.EqOn
      (fun τ ↦ ODE.twoPointGreen periodicOp M periodicBC (Set.projIcc 0 1 zero_le_one τ).1 s)
      (fun τ ↦ greenHomPeriodic M τ s) (Set.uIcc 0 1) := fun τ hτ ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hτ
    dsimp only
    rw [Set.projIcc_of_mem zero_le_one hτ]
    exact twoPointGreen_periodic_eq hM τ hτ s hs
  rw [intervalIntegral.integral_congr heq]
  exact integral_greenHomPeriodic_eq hM hs

/-- Equivalence of the abstract single-functional nonresonance condition
$\delta C(\omega_1) \neq 1$ with $\delta \neq M$ when $M \neq 0$. -/
theorem periodic_nonresonance_iff {M : ℝ} (hM : M ≠ 0) (δ : ℝ) :
    δ * periodicIntegralFunctional
        (restrictCont
          (ODE.contDiff_omegaBasis periodicOp M periodicBC 0).continuous.continuousOn) ≠ 1 ↔
      δ ≠ M := by
  rw [periodicIntegralFunctional_omegaBasis hM]
  exact ⟨fun h hδM ↦ h (by rw [hδM]; field_simp), fun hδM h ↦ hδM (by field_simp at h; exact h)⟩

/-- Identification of the explicit perturbed periodic Green's function `greenPeriodic δ M` with
the abstract shared-functional rank-one perturbation formula on $[0, 1] \times [0, 1]$ for
$M \neq 0$ and $\delta \neq M$. -/
theorem greenPeriodic_eq_sharedFormula {M δ : ℝ} (hM : M ≠ 0) (hδM : δ ≠ M) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    greenPeriodic δ M t s =
      ODE.twoPointGreen periodicOp M periodicBC t s +
        ((δ * ODE.omegaBasis periodicOp M periodicBC 0 t) /
          (1 - δ * periodicIntegralFunctional
            (restrictCont
              (ODE.contDiff_omegaBasis periodicOp M periodicBC 0).continuous.continuousOn))) *
        rieszEval periodicIntegralFunctional
          (fun τ : Set.Icc (0 : ℝ) 1 ↦ ODE.twoPointGreen periodicOp M periodicBC τ.1 s) := by
  rw [twoPointGreen_periodic_eq hM t ht s hs, omegaBasis_periodic_eq hM t ht,
    periodicIntegralFunctional_omegaBasis hM, rieszEval_periodic_twoPointGreen hM hs,
    greenPeriodic_def, ← omegaPeriodic_def]
  have hsub : M - δ ≠ 0 := sub_ne_zero.mpr hδM.symm
  field_simp
  ring

/-- Left-continuous and right-continuous diagonal conventions for the perturbed periodic Green's
function yield the identical integral operator against any continuous forcing $\sigma$. -/
theorem integral_greenPeriodicLeftDiag_eq (δ M t : ℝ) (σ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (∫ s in (0 : ℝ)..1, greenPeriodicLeftDiag δ M t s * σ (Set.projIcc 0 1 zero_le_one s)) =
      ∫ s in (0 : ℝ)..1, greenPeriodic δ M t s * σ (Set.projIcc 0 1 zero_le_one s) := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ t} = 0)] with s hne _
  rw [greenPeriodicLeftDiag_def, greenPeriodic_def, greenHomPeriodicLeftDiag_def,
    greenHomPeriodic_def]
  simp only [lt_iff_le_and_ne.trans (and_iff_left hne)]

private lemma intervalIntegrable_greenHomPeriodic_mul (M t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (σ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IntervalIntegrable
      (fun s ↦ greenHomPeriodic M t s * σ (Set.projIcc 0 1 zero_le_one s)) volume 0 1 := by
  let σ_ext : ℝ → ℝ := fun s ↦ σ (Set.projIcc 0 1 zero_le_one s)
  have hσ : Continuous σ_ext := σ.continuous.comp continuous_projIcc
  set c : ℝ := 1 / (1 - Real.exp (-M))
  have h1 : IntervalIntegrable (fun s ↦ greenHomPeriodic M t s * σ_ext s) volume 0 t := by
    refine (intervalIntegrable_congr_uIoo (f := fun s ↦ c * Real.exp (-M * (t - s)) * σ_ext s)
      ?_).mp ((by fun_prop : Continuous fun s ↦ c * Real.exp (-M * (t - s)) * σ_ext s
        ).intervalIntegrable 0 t)
    intro s hs
    rw [Set.uIoo_of_le ht.1] at hs
    simp only [greenHomPeriodic_def, c, ite_eq_left_iff.mpr fun h ↦ absurd hs.2.le h]
  have h2 : IntervalIntegrable (fun s ↦ greenHomPeriodic M t s * σ_ext s) volume t 1 := by
    refine (intervalIntegrable_congr_uIoo (f := fun s ↦ c * Real.exp (-M * (t - s + 1)) * σ_ext s)
      ?_).mp ((by fun_prop : Continuous fun s ↦ c * Real.exp (-M * (t - s + 1)) * σ_ext s
        ).intervalIntegrable t 1)
    intro s hs
    rw [Set.uIoo_of_le ht.2] at hs
    simp only [greenHomPeriodic_def, c, ite_eq_right_iff.mpr fun h ↦ absurd hs.1 (not_lt.mpr h)]
  exact h1.trans h2

/-- Unique solvability of the perturbed periodic problem via `greenPeriodic` when $M \neq 0$ and
$\delta \neq M$. -/
theorem existsUnique_periodicNonlocalSol_of_ne_zero {M δ : ℝ} (hM : M ≠ 0) (hδM : δ ≠ M)
    (σ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    let u : ℝ → ℝ := fun t ↦
      ∫ s in (0 : ℝ)..1, greenPeriodic δ M t s * σ (Set.projIcc 0 1 zero_le_one s)
    IsPeriodicNonlocalSol M δ σ u ∧
      ∀ u' : ℝ → ℝ, IsPeriodicNonlocalSol M δ σ u' → Set.EqOn u' u (Set.Icc 0 1) := by
  intro u
  have huniq : ODE.HomBVPUnique periodicOp M periodicBC := (homBVPUnique_periodic_iff M).mpr hM
  let σ_ext : ℝ → ℝ := fun s ↦ σ (Set.projIcc 0 1 zero_le_one s)
  have hσ_cont : Continuous σ_ext := σ.continuous.comp continuous_projIcc
  let I_σ : ℝ := ∫ s in (0 : ℝ)..1, σ_ext s
  let c : ℝ := (δ / (M - δ)) * I_σ
  let v : ℝ → ℝ := fun t ↦
    ∫ s in (0 : ℝ)..1, ODE.twoPointGreen periodicOp M periodicBC t s * σ_ext s
  have hv_cont : ContinuousOn v (Set.Icc 0 1) :=
    (ODE.contDiffOn_integral_twoPointGreen periodicOp M periodicBC σ).continuousOn
  have hCv : (∫ t in (0 : ℝ)..1, v t) = (1 / M) * I_σ := by
    rw [← periodicIntegralFunctional_restrictCont hv_cont,
      ← twoPointGreenIntegralCont_def,
      rieszEval_integral_twoPointGreen periodicOp M periodicBC periodicIntegralFunctional σ]
    have heq : Set.EqOn
        (fun s ↦ rieszEval periodicIntegralFunctional
          (fun τ : Set.Icc (0 : ℝ) 1 ↦ ODE.twoPointGreen periodicOp M periodicBC τ.1 s) * σ_ext s)
        (fun s ↦ (1 / M) * σ_ext s) (Set.uIcc 0 1) := fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      dsimp only
      rw [rieszEval_periodic_twoPointGreen hM hs]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
  let w : ℝ → ℝ := fun t ↦ v t + ∑ i : Fin 1, c * ODE.omegaBasis periodicOp M periodicBC i t
  have hw_bvp : ODE.IsLinearBVPSol periodicOp M periodicBC σ (fun _ ↦ c) w :=
    ODE.integral_add_omegaBasis_isLinearBVPSol huniq σ (fun _ ↦ c)
  have hw_per : IsPeriodicNonlocalSol M δ σ w := by
    rcases (ODE.isLinearBVPSol_def _ _ _ _ _ _).mp hw_bvp with ⟨hw_cd, hw_ode, hw_bc⟩
    rw [isPeriodicNonlocalSol_def]
    refine ⟨hw_cd, fun t ht ↦ by simpa using hw_ode t ht, ?_⟩
    have hw_bc0 := congrFun hw_bc 0
    rw [periodicBC_evalWithin_zero] at hw_bc0
    have hω_cd := ODE.contDiff_omegaBasis periodicOp M periodicBC 0
    have hw_eq : w = fun t ↦ v t + c * ODE.omegaBasis periodicOp M periodicBC 0 t := by
      ext t; simp [w]
    have hint_ω : (∫ t in (0 : ℝ)..1, ODE.omegaBasis periodicOp M periodicBC 0 t) = 1 / M := by
      rw [← periodicIntegralFunctional_restrictCont hω_cd.continuous.continuousOn,
        periodicIntegralFunctional_omegaBasis hM]
    rw [hw_bc0, hw_eq, intervalIntegral.integral_add
      (hv_cont.intervalIntegrable_of_Icc zero_le_one)
      ((hω_cd.continuous.const_mul c).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, hCv, hint_ω]
    have hsub : M - δ ≠ 0 := sub_ne_zero.mpr hδM.symm
    dsimp only [c]; field_simp; ring
  have hwu : Set.EqOn w u (Set.Icc 0 1) := fun t ht ↦ by
    have heq_hom : (∫ s in (0 : ℝ)..1, greenHomPeriodic M t s * σ_ext s) = v t :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hs
        rw [twoPointGreen_periodic_eq hM t ht s hs]
    have hu_split : u t = (δ / (M - δ)) * omegaPeriodic M t * I_σ + v t := by
      dsimp only [u, I_σ]
      have hfun : (fun s ↦ greenPeriodic δ M t s * σ_ext s) =
          fun s ↦ (δ / (M - δ)) * omegaPeriodic M t * σ_ext s +
            greenHomPeriodic M t s * σ_ext s :=
        funext fun s ↦ by rw [greenPeriodic_def, ← omegaPeriodic_def, add_mul]
      rw [hfun, intervalIntegral.integral_add ((hσ_cont.const_mul _).intervalIntegrable 0 1)
        (intervalIntegrable_greenHomPeriodic_mul M t ht σ),
        intervalIntegral.integral_const_mul, heq_hom]
    simp only [w, Fin.sum_univ_one, omegaBasis_periodic_eq hM t ht, hu_split, c]
    ring
  have hu_sol : IsPeriodicNonlocalSol M δ σ u := eqOn_periodicNonlocalSol hw_per hwu
  exact ⟨hu_sol, fun _ hu' ↦ eqOn_of_ne_spectrum hδM hu' hu_sol⟩

/-! ### 4. Degenerate Eigenvalue Case `M = 0`, `δ ≠ 0` and Complete Solvability Criterion -/

private lemma intervalIntegrable_greenPeriodicZero_left (δ t : ℝ) (ht0 : 0 ≤ t)
    (σ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IntervalIntegrable
      (fun s ↦ greenPeriodicZero δ t s * σ (Set.projIcc 0 1 zero_le_one s)) volume 0 t := by
  let σ_ext : ℝ → ℝ := fun s ↦ σ (Set.projIcc 0 1 zero_le_one s)
  have hσ : Continuous σ_ext := σ.continuous.comp continuous_projIcc
  refine (intervalIntegrable_congr_uIoo (f := fun s ↦ (s - 1 / δ) * σ_ext s) ?_).mp
    ((by fun_prop : Continuous fun s ↦ (s - 1 / δ) * σ_ext s).intervalIntegrable 0 t)
  intro s hs
  rw [Set.uIoo_of_le ht0] at hs
  simp only [greenPeriodicZero_def, σ_ext, ite_eq_left_iff.mpr fun h ↦ absurd hs.2.le h]

private lemma intervalIntegrable_greenPeriodicZero_right (δ t : ℝ) (ht1 : t ≤ 1)
    (σ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IntervalIntegrable
      (fun s ↦ greenPeriodicZero δ t s * σ (Set.projIcc 0 1 zero_le_one s)) volume t 1 := by
  let σ_ext : ℝ → ℝ := fun s ↦ σ (Set.projIcc 0 1 zero_le_one s)
  have hσ : Continuous σ_ext := σ.continuous.comp continuous_projIcc
  refine (intervalIntegrable_congr_uIoo (f := fun s ↦ (s - 1 / δ - 1) * σ_ext s) ?_).mp
    ((by fun_prop : Continuous fun s ↦ (s - 1 / δ - 1) * σ_ext s).intervalIntegrable t 1)
  intro s hs
  rw [Set.uIoo_of_le ht1] at hs
  simp only [greenPeriodicZero_def, σ_ext,
    ite_eq_right_iff.mpr fun h ↦ absurd hs.1 (not_lt.mpr h)]

/-- Left-continuous and right-continuous diagonal conventions for `greenPeriodicZero` yield the
identical integral operator against any continuous forcing $\sigma$. -/
theorem integral_greenPeriodicZeroLeftDiag_eq (δ t : ℝ) (σ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (∫ s in (0 : ℝ)..1, greenPeriodicZeroLeftDiag δ t s * σ (Set.projIcc 0 1 zero_le_one s)) =
      ∫ s in (0 : ℝ)..1, greenPeriodicZero δ t s * σ (Set.projIcc 0 1 zero_le_one s) := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬s ≠ t} = 0)] with s hne _
  rw [greenPeriodicZeroLeftDiag_def, greenPeriodicZero_def]
  simp only [lt_iff_le_and_ne.trans (and_iff_left hne)]

/-- Unique solvability of the perturbed periodic problem via `greenPeriodicZero` in the degenerate
eigenvalue case $M = 0$, $\delta \neq 0$ (even though $M = 0$ is an eigenvalue of the homogeneous
two-point periodic problem). -/
theorem existsUnique_periodicNonlocalSol_zero {δ : ℝ} (hδ : δ ≠ 0)
    (σ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    let u : ℝ → ℝ := fun t ↦
      ∫ s in (0 : ℝ)..1, greenPeriodicZero δ t s * σ (Set.projIcc 0 1 zero_le_one s)
    IsPeriodicNonlocalSol 0 δ σ u ∧
      ∀ u' : ℝ → ℝ, IsPeriodicNonlocalSol 0 δ σ u' → Set.EqOn u' u (Set.Icc 0 1) := by
  intro u
  let σ_ext : ℝ → ℝ := fun s ↦ σ (Set.projIcc 0 1 zero_le_one s)
  have hσ_cont : Continuous σ_ext := σ.continuous.comp continuous_projIcc
  let C₀ : ℝ := ∫ s in (0 : ℝ)..1, (s - 1 / δ - 1) * σ_ext s
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, σ_ext s
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (σ_ext t) t :=
    fun t ↦ (intervalIntegral.integral_hasStrictDerivAt_right
      (hσ_cont.intervalIntegrable 0 t) (hσ_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hσ_cont.continuousAt).hasDerivAt
  have hF_diff : Differentiable ℝ F := fun t ↦ (hF_deriv t).differentiableAt
  have hF_cd : ContDiff ℝ 1 F :=
    contDiff_one_iff_deriv.mpr
      ⟨hF_diff, by simpa [funext fun t ↦ (hF_deriv t).deriv] using hσ_cont⟩
  let w₀ : ℝ → ℝ := fun t ↦ C₀ + F t
  have hw₀_u : Set.EqOn w₀ u (Set.Icc 0 1) := fun t ht ↦ by
    have heq_left : (∫ s in (0 : ℝ)..t, greenPeriodicZero δ t s * σ_ext s) =
        (∫ s in (0 : ℝ)..t, (s - 1 / δ - 1) * σ_ext s) + F t := by
      have hcongr : Set.EqOn (fun s ↦ greenPeriodicZero δ t s * σ_ext s)
          (fun s ↦ (s - 1 / δ - 1) * σ_ext s + σ_ext s) (Set.uIoo 0 t) := fun s hs ↦ by
        rw [Set.uIoo_of_le ht.1] at hs
        simp only [greenPeriodicZero_def, ite_eq_left_iff.mpr fun h ↦ absurd hs.2.le h]; ring
      rw [intervalIntegral.integral_congr_uIoo hcongr,
        intervalIntegral.integral_add
          ((by fun_prop : Continuous fun s ↦ (s - 1 / δ - 1) * σ_ext s).intervalIntegrable 0 t)
          (hσ_cont.intervalIntegrable 0 t)]
    have heq_right : (∫ s in t..1, greenPeriodicZero δ t s * σ_ext s) =
        ∫ s in t..1, (s - 1 / δ - 1) * σ_ext s :=
      intervalIntegral.integral_congr_uIoo fun s hs ↦ by
        rw [Set.uIoo_of_le ht.2] at hs
        simp only [greenPeriodicZero_def, ite_eq_right_iff.mpr fun h ↦ absurd hs.1 (not_lt.mpr h)]
    have h_aff : Continuous (fun s ↦ (s - 1 / δ - 1) * σ_ext s) := by fun_prop
    have hC₀_split : C₀ = (∫ s in (0 : ℝ)..t, (s - 1 / δ - 1) * σ_ext s) +
        ∫ s in t..1, (s - 1 / δ - 1) * σ_ext s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (h_aff.intervalIntegrable 0 t) (h_aff.intervalIntegrable t 1)).symm
    dsimp only [w₀, u]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_greenPeriodicZero_left δ t ht.1 σ)
      (intervalIntegrable_greenPeriodicZero_right δ t ht.2 σ),
      heq_left, heq_right, hC₀_split]
    ring
  have hw₀_sol : IsPeriodicNonlocalSol 0 δ σ w₀ := by
    rw [isPeriodicNonlocalSol_def]
    refine ⟨(contDiff_const.add hF_cd).contDiffOn, fun t ht ↦ ?_, ?_⟩
    · have hd : HasDerivAt w₀ (σ_ext t) t := by simpa [w₀] using (hF_deriv t).const_add C₀
      rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht), zero_mul, add_zero]
      dsimp only [σ_ext]
      rw [Set.projIcc_of_mem zero_le_one ht]
    · have hF0 : F 0 = 0 := intervalIntegral.integral_same
      have hs1_cont : Continuous (fun s ↦ (s - 1) * σ_ext s) := by fun_prop
      have h_ibp : (∫ t in (0 : ℝ)..1, F t) = -∫ s in (0 : ℝ)..1, (s - 1) * σ_ext s := by
        have hg : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun x ↦ (x - 1) * F x) (F t + (t - 1) * σ_ext t) t := fun t _ ↦ by
          have h := ((hasDerivAt_id t).sub_const (1 : ℝ)).mul (hF_deriv t)
          change HasDerivAt (fun x ↦ (x - 1) * F x) (1 * F t + (t - 1) * σ_ext t) t at h
          rwa [one_mul] at h
        have hsum_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hg
          ((hF_diff.continuous.intervalIntegrable 0 1).add (hs1_cont.intervalIntegrable 0 1))
        rw [intervalIntegral.integral_add (hF_diff.continuous.intervalIntegrable 0 1)
          (hs1_cont.intervalIntegrable 0 1)] at hsum_int
        simp only [sub_self, zero_mul, hF0, mul_zero] at hsum_int
        linarith
      have hint_w₀ : (∫ t in (0 : ℝ)..1, w₀ t) = (-1 / δ) * F 1 := by
        dsimp only [w₀, C₀, F]
        rw [intervalIntegral.integral_add intervalIntegrable_const
          (hF_diff.continuous.intervalIntegrable 0 1), intervalIntegral.integral_const,
          sub_zero, one_smul, h_ibp, ← sub_eq_add_neg, ← intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun s ↦ (s - 1 / δ - 1) * σ_ext s).intervalIntegrable 0 1)
          (hs1_cont.intervalIntegrable 0 1), ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      dsimp only [w₀]
      rw [hF0, add_zero, hint_w₀]; field_simp; ring
  have hu_sol : IsPeriodicNonlocalSol 0 δ σ u := eqOn_periodicNonlocalSol hw₀_sol hw₀_u
  exact ⟨hu_sol, fun _ hu' ↦ eqOn_of_ne_spectrum hδ hu' hu_sol⟩

/-- Complete solvability characterization: the perturbed first-order periodic problem has a unique
solution on $[0, 1]$ for every continuous forcing $\sigma \in C([0, 1], \mathbb{R})$ if and only
if $\delta \neq M$. -/
theorem existsUnique_periodicNonlocalSol_iff (M δ : ℝ) :
    (∀ σ : C(Set.Icc (0 : ℝ) 1, ℝ),
      (∃ u : ℝ → ℝ, IsPeriodicNonlocalSol M δ σ u) ∧
        (∀ u₁ u₂ : ℝ → ℝ, IsPeriodicNonlocalSol M δ σ u₁ →
          IsPeriodicNonlocalSol M δ σ u₂ → Set.EqOn u₁ u₂ (Set.Icc 0 1))) ↔
      δ ≠ M := by
  constructor
  · intro h hδM
    subst δ
    obtain ⟨u, hu, t₀, ht₀, hut₀⟩ := (periodicSpectrum_iff M M).mpr rfl
    have h0 : IsPeriodicNonlocalSol M M 0 0 :=
      (isPeriodicNonlocalSol_def M M 0 0).mpr ⟨contDiffOn_const, fun t _ ↦ by simp, by simp⟩
    exact hut₀ ((h 0).2 u 0 hu h0 ht₀)
  · intro hδM σ
    by_cases hM : M = 0
    · subst M
      exact ⟨⟨_, (existsUnique_periodicNonlocalSol_zero hδM σ).1⟩,
        fun _ _ ↦ eqOn_of_ne_spectrum hδM⟩
    · exact ⟨⟨_, (existsUnique_periodicNonlocalSol_of_ne_zero hM hδM σ).1⟩,
        fun _ _ ↦ eqOn_of_ne_spectrum hδM⟩

/-! ### 5. Abstract Boundary-Value Reflection Proof of Kernel Antisymmetry -/

/-- Reflection involution $\sigma \mapsto (t \mapsto \sigma(1 - t))$ on
$C([0, 1], \mathbb{R})$. -/
def reflectIccCont (σ : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun t := σ ⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩
  continuous_toFun :=
    σ.continuous.comp ((continuous_const.sub continuous_subtype_val).subtype_mk _)

/-- Definitional formula for `reflectIccCont`. -/
theorem reflectIccCont_def (σ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    reflectIccCont σ =
      ⟨fun t ↦ σ ⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩,
        σ.continuous.comp ((continuous_const.sub continuous_subtype_val).subtype_mk _)⟩ := by rfl

/-- Pointwise evaluation of `reflectIccCont`. -/
@[simp]
theorem reflectIccCont_apply (σ : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    reflectIccCont σ t = σ ⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩ := by rfl

/-- `reflectIccCont` is an involution on $C([0, 1], \mathbb{R})$. -/
@[simp]
theorem reflectIccCont_involutive (σ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    reflectIccCont (reflectIccCont σ) = σ := by
  ext ⟨t, ht⟩; simp

private lemma integral_mul_reflectIccCont (K : ℝ → ℝ) (φ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (∫ s in (0 : ℝ)..1, K s * φ (Set.projIcc 0 1 zero_le_one s)) =
      ∫ s in (0 : ℝ)..1, K (1 - s) * reflectIccCont φ (Set.projIcc 0 1 zero_le_one s) := by
  have hc := intervalIntegral.integral_comp_sub_left
    (fun s ↦ K s * φ (Set.projIcc 0 1 zero_le_one s)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [sub_self, sub_zero] at hc
  rw [← hc]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  have hs' : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩
  rw [Set.projIcc_of_mem zero_le_one hs, Set.projIcc_of_mem zero_le_one hs',
    reflectIccCont_apply]

/-- Reflection transformation of solutions: if $u$ solves the perturbed periodic problem for
$(M, \delta, \sigma)$, then $v(t) := u(1 - t)$ solves the reflected problem for
$(-M, -\delta, -\sigma(1 - \cdot))$. -/
theorem isPeriodicNonlocalSol_reflect {M δ : ℝ} {σ : C(Set.Icc (0 : ℝ) 1, ℝ)} {u : ℝ → ℝ}
    (hu : IsPeriodicNonlocalSol M δ σ u) :
    IsPeriodicNonlocalSol (-M) (-δ) (-reflectIccCont σ) (fun t ↦ u (1 - t)) := by
  rw [isPeriodicNonlocalSol_def] at hu ⊢
  rcases hu with ⟨hcd, hode, hbc⟩
  have hmaps : Set.MapsTo (fun t : ℝ ↦ 1 - t) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun t ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have hdiff : DifferentiableOn ℝ u (Set.Icc 0 1) := hcd.differentiableOn one_ne_zero
  refine ⟨hcd.comp (contDiff_const.sub contDiff_id).contDiffOn hmaps, fun t ht ↦ ?_, ?_⟩
  · have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := hmaps ht
    have h2 : HasDerivWithinAt (fun x : ℝ ↦ 1 - x) (-1) (Set.Icc 0 1) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).hasDerivWithinAt
        (s := Set.Icc 0 1)
      change HasDerivWithinAt (fun x : ℝ ↦ 1 - x) (0 - 1) (Set.Icc 0 1) t at h
      rwa [zero_sub] at h
    have hcomp : HasDerivWithinAt (fun x ↦ u (1 - x))
        (derivWithin u (Set.Icc 0 1) (1 - t) * -1) (Set.Icc 0 1) t :=
      (hdiff (1 - t) ht').hasDerivWithinAt.comp t h2 hmaps
    rw [hcomp.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    simp only [ContinuousMap.neg_apply, reflectIccCont_apply]
    linarith [hode (1 - t) ht']
  · have hc := intervalIntegral.integral_comp_sub_left u (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_self, sub_zero] at hc
    rw [sub_zero, sub_self, hc]
    linarith

/- Integral reflection identity deduced directly from boundary-value uniqueness: for any pair of
kernels `G_pos` and `G_neg` representing solutions of the `(M, δ)` and `(-M, -δ)` periodic problems
(`δ ≠ M`), integrating against any reflected forcing agrees across `t ↦ G_pos t (1 - ·)` and
`t ↦ -G_neg (1 - t) ·`. -/
private lemma periodic_green_integral_symm {M δ : ℝ} (hδM : δ ≠ M) (G_pos G_neg : ℝ → ℝ → ℝ)
    (hG_pos : ∀ σ : C(Set.Icc (0 : ℝ) 1, ℝ),
      IsPeriodicNonlocalSol M δ σ
        (fun t ↦ ∫ s in (0 : ℝ)..1, G_pos t s * σ (Set.projIcc 0 1 zero_le_one s)))
    (hG_neg : ∀ τ : C(Set.Icc (0 : ℝ) 1, ℝ),
      IsPeriodicNonlocalSol (-M) (-δ) τ
        (fun t ↦ ∫ s in (0 : ℝ)..1, G_neg t s * τ (Set.projIcc 0 1 zero_le_one s)))
    (σ : C(Set.Icc (0 : ℝ) 1, ℝ)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..1,
        G_pos t (1 - s) * reflectIccCont σ (Set.projIcc 0 1 zero_le_one s)) =
      ∫ s in (0 : ℝ)..1,
        (-G_neg (1 - t) s) * reflectIccCont σ (Set.projIcc 0 1 zero_le_one s) := by
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have hvw := eqOn_of_ne_spectrum (fun h : -δ = -M ↦ hδM (by linarith))
    (isPeriodicNonlocalSol_reflect (hG_pos σ)) (hG_neg (-reflectIccCont σ)) ht'
  dsimp only at hvw
  rw [sub_sub_cancel, integral_mul_reflectIccCont (G_pos t) σ] at hvw
  exact hvw.trans (intervalIntegral.integral_congr fun s _ ↦ by
    simp only [ContinuousMap.neg_apply]; ring)

private lemma eq_zero_of_integral_mul_cont_eq_zero {D : ℝ → ℝ}
    (hD_int : ∀ φ : C(Set.Icc (0 : ℝ) 1, ℝ),
      IntervalIntegrable (fun s ↦ D s * φ (Set.projIcc 0 1 zero_le_one s)) volume 0 1)
    (hzero : ∀ φ : C(Set.Icc (0 : ℝ) 1, ℝ),
      (∫ s in (0 : ℝ)..1, D s * φ (Set.projIcc 0 1 zero_le_one s)) = 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) (hcont : ContinuousWithinAt D (Set.Icc 0 1) s₀) :
    D s₀ = 0 := by
  have nonpos_of_pos : ∀ {E : ℝ → ℝ},
      (∀ φ : C(Set.Icc (0 : ℝ) 1, ℝ),
        IntervalIntegrable (fun s ↦ E s * φ (Set.projIcc 0 1 zero_le_one s)) volume 0 1) →
      (∀ φ : C(Set.Icc (0 : ℝ) 1, ℝ),
        (∫ s in (0 : ℝ)..1, E s * φ (Set.projIcc 0 1 zero_le_one s)) = 0) →
      ContinuousWithinAt E (Set.Icc 0 1) s₀ → E s₀ ≤ 0 := by
    intro E hE_int hE_zero hE_cont
    by_contra hpos
    replace hpos : 0 < E s₀ := not_le.mp hpos
    obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp hE_cont (E s₀ / 2) (half_pos hpos)
    let ψ : ℝ → ℝ := fun x ↦ max 0 (r - |x - s₀|)
    have hψ_cont : Continuous ψ :=
      continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)
    let φ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨(Set.Icc 0 1).domRestrict ψ, hψ_cont.continuousOn.domRestrict⟩
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (E s₀ / 2) * ψ x ≤ E x * φ (Set.projIcc 0 1 zero_le_one x) := fun x hx ↦ by
      rw [Set.projIcc_of_mem zero_le_one hx]
      change (E s₀ / 2) * ψ x ≤ E x * ψ x
      by_cases hdist : |x - s₀| < r
      · have hEx := hball hx (by simpa [Real.dist_eq] using hdist)
        rw [Real.dist_eq, abs_lt] at hEx
        exact mul_le_mul_of_nonneg_right (by linarith) (le_max_left 0 _)
      · simp [ψ, max_eq_left (by linarith [not_lt.mp hdist] : r - |x - s₀| ≤ 0)]
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      ((hψ_cont.const_mul (E s₀ / 2)).intervalIntegrable 0 1) (hE_int φ) hpt
    rw [hE_zero φ, intervalIntegral.integral_const_mul] at hmono
    let a₁ : ℝ := max 0 (s₀ - r / 2)
    let b₁ : ℝ := min 1 (s₀ + r / 2)
    have hab₁ : a₁ < b₁ := by
      dsimp only [a₁, b₁]; rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨zero_lt_one, by linarith [hs₀.1]⟩, ⟨by linarith [hs₀.2], by linarith⟩⟩
    have hI1 : 0 ≤ ∫ x in (0 : ℝ)..a₁, ψ x :=
      intervalIntegral.integral_nonneg (le_max_left _ _) fun _ _ ↦ le_max_left 0 _
    have hI3 : 0 ≤ ∫ x in b₁..1, ψ x :=
      intervalIntegral.integral_nonneg (min_le_left _ _) fun _ _ ↦ le_max_left 0 _
    have hI2 : (b₁ - a₁) * (r / 2) ≤ ∫ x in a₁..b₁, ψ x := by
      have hconst : (b₁ - a₁) * (r / 2) = ∫ _ in a₁..b₁, (r / 2) := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hab₁.le intervalIntegrable_const
        (hψ_cont.intervalIntegrable a₁ b₁) fun x hx ↦ ?_
      have hx_lo : s₀ - r / 2 ≤ x := (le_max_right 0 (s₀ - r / 2)).trans hx.1
      have hx_hi : x ≤ s₀ + r / 2 := hx.2.trans (min_le_right 1 (s₀ + r / 2))
      have habs : |x - s₀| ≤ r / 2 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      exact (show r / 2 ≤ r - |x - s₀| by linarith).trans (le_max_right 0 _)
    have hsplit : (∫ x in (0 : ℝ)..1, ψ x) =
        (∫ x in (0 : ℝ)..a₁, ψ x) + (∫ x in a₁..b₁, ψ x) + ∫ x in b₁..1, ψ x := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hψ_cont.intervalIntegrable 0 a₁) (hψ_cont.intervalIntegrable a₁ b₁),
        intervalIntegral.integral_add_adjacent_intervals
        (hψ_cont.intervalIntegrable 0 b₁) (hψ_cont.intervalIntegrable b₁ 1)]
    have hψ_pos : 0 < ∫ x in (0 : ℝ)..1, ψ x := by
      have hmid : 0 < (b₁ - a₁) * (r / 2) := mul_pos (sub_pos.mpr hab₁) (half_pos hr)
      linarith
    nlinarith [mul_pos (half_pos hpos) hψ_pos]
  have hge : -D s₀ ≤ 0 := by
    refine nonpos_of_pos (E := fun s ↦ -D s) (fun φ ↦ ?_) (fun φ ↦ ?_) hcont.neg
    · exact ((hD_int φ).neg : IntervalIntegrable
        (fun s ↦ -(D s * φ (Set.projIcc 0 1 zero_le_one s))) volume 0 1).congr
        fun _ _ ↦ (neg_mul _ _).symm
    · simp only [neg_mul, intervalIntegral.integral_neg, hzero φ, neg_zero]
  linarith [nonpos_of_pos hD_int hzero hcont]

/- Abstract BVP deduction of pointwise off-diagonal reflection antisymmetry
`G(t, s, δ, M) = -G(1 - t, 1 - s, -δ, -M)` for any solution kernels continuous in `s` away from
the diagonal `s = t`. -/
private lemma periodic_green_symm_of_bvp {M δ : ℝ} (hδM : δ ≠ M) (G_pos G_neg : ℝ → ℝ → ℝ)
    (hG_pos : ∀ σ : C(Set.Icc (0 : ℝ) 1, ℝ),
      IsPeriodicNonlocalSol M δ σ
        (fun t ↦ ∫ s in (0 : ℝ)..1, G_pos t s * σ (Set.projIcc 0 1 zero_le_one s)))
    (hG_neg : ∀ τ : C(Set.Icc (0 : ℝ) 1, ℝ),
      IsPeriodicNonlocalSol (-M) (-δ) τ
        (fun t ↦ ∫ s in (0 : ℝ)..1, G_neg t s * τ (Set.projIcc 0 1 zero_le_one s)))
    (hint_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ φ : C(Set.Icc (0 : ℝ) 1, ℝ),
      IntervalIntegrable (fun s ↦ G_pos t s * φ (Set.projIcc 0 1 zero_le_one s)) volume 0 1)
    (hint_neg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ φ : C(Set.Icc (0 : ℝ) 1, ℝ),
      IntervalIntegrable (fun s ↦ G_neg t s * φ (Set.projIcc 0 1 zero_le_one s)) volume 0 1)
    (hcont_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, t ≠ s →
      ContinuousWithinAt (fun x ↦ G_pos t x) (Set.Icc 0 1) s)
    (hcont_neg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, t ≠ s →
      ContinuousWithinAt (fun x ↦ G_neg t x) (Set.Icc 0 1) s)
    {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hne : t ≠ s) :
    G_pos t s = -G_neg (1 - t) (1 - s) := by
  let D : ℝ → ℝ := fun x ↦ G_pos t x + G_neg (1 - t) (1 - x)
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have hs' : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩
  have hneg_int : ∀ φ : C(Set.Icc (0 : ℝ) 1, ℝ),
      IntervalIntegrable
        (fun x ↦ G_neg (1 - t) (1 - x) * φ (Set.projIcc 0 1 zero_le_one x)) volume 0 1 := by
    intro φ
    have hc := ((hint_neg (1 - t) ht' (reflectIccCont φ)).comp_sub_left (1 : ℝ)).symm
    simp only [sub_self, sub_zero] at hc
    refine hc.congr fun x hx ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hx
    have hx' : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hxIcc.2, sub_le_self 1 hxIcc.1⟩
    rw [Set.projIcc_of_mem zero_le_one hx', reflectIccCont_apply,
      Set.projIcc_of_mem zero_le_one hxIcc]
    simp
  have hD_int : ∀ φ : C(Set.Icc (0 : ℝ) 1, ℝ),
      IntervalIntegrable (fun x ↦ D x * φ (Set.projIcc 0 1 zero_le_one x)) volume 0 1 :=
    fun φ ↦ ((hint_pos t ht φ).add (hneg_int φ)).congr fun _ _ ↦ (add_mul _ _ _).symm
  have hD_zero : ∀ φ : C(Set.Icc (0 : ℝ) 1, ℝ),
      (∫ x in (0 : ℝ)..1, D x * φ (Set.projIcc 0 1 zero_le_one x)) = 0 := fun φ ↦ by
    have hR := (integral_mul_reflectIccCont (fun x ↦ -G_neg (1 - t) (1 - x)) φ).symm
    simp only [sub_sub_cancel] at hR
    have heq_int : (∫ x in (0 : ℝ)..1, G_pos t x * φ (Set.projIcc 0 1 zero_le_one x)) =
        ∫ x in (0 : ℝ)..1, (-G_neg (1 - t) (1 - x)) * φ (Set.projIcc 0 1 zero_le_one x) := by
      rw [integral_mul_reflectIccCont (G_pos t) φ,
        periodic_green_integral_symm hδM G_pos G_neg hG_pos hG_neg φ ht, hR]
    rw [show (fun x ↦ D x * φ (Set.projIcc 0 1 zero_le_one x)) =
        fun x ↦ G_pos t x * φ (Set.projIcc 0 1 zero_le_one x) +
          G_neg (1 - t) (1 - x) * φ (Set.projIcc 0 1 zero_le_one x) from
        funext fun _ ↦ add_mul _ _ _,
      intervalIntegral.integral_add (hint_pos t ht φ) (hneg_int φ), heq_int]
    simp only [neg_mul, intervalIntegral.integral_neg]; ring
  have hD_cont : ContinuousWithinAt D (Set.Icc 0 1) s :=
    (hcont_pos t ht s hs hne).add
      ((hcont_neg (1 - t) ht' (1 - s) hs' (fun h ↦ hne (by linarith))).comp
        (continuous_const.sub continuous_id).continuousWithinAt
        fun x hx ↦ ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩)
  have hDs := eq_zero_of_integral_mul_cont_eq_zero hD_int hD_zero hs hD_cont
  dsimp only [D] at hDs
  linarith

private lemma continuousAt_greenPeriodic_of_ne (δ M t : ℝ) {s : ℝ} (hne : t ≠ s) :
    ContinuousAt (fun x ↦ greenPeriodic δ M t x) s := by
  rcases lt_or_gt_of_ne hne with hts | hst
  · refine (by fun_prop : ContinuousAt
        (fun x ↦ (δ / (M - δ)) * (Real.exp (-M * t) / (1 - Real.exp (-M))) +
          (1 / (1 - Real.exp (-M))) * Real.exp (-M * (t - x + 1))) s).congr
      (eventually_of_mem (Ioi_mem_nhds hts) fun x hx ↦ ?_)
    simp only [greenPeriodic_def, greenHomPeriodic_def,
      ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)]
  · refine (by fun_prop : ContinuousAt
        (fun x ↦ (δ / (M - δ)) * (Real.exp (-M * t) / (1 - Real.exp (-M))) +
          (1 / (1 - Real.exp (-M))) * Real.exp (-M * (t - x))) s).congr
      (eventually_of_mem (Iio_mem_nhds hst) fun x hx ↦ ?_)
    simp only [greenPeriodic_def, greenHomPeriodic_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hx) h]

private lemma continuousAt_greenPeriodicZero_of_ne (δ t : ℝ) {s : ℝ} (hne : t ≠ s) :
    ContinuousAt (fun x ↦ greenPeriodicZero δ t x) s := by
  rcases lt_or_gt_of_ne hne with hts | hst
  · refine (by fun_prop : ContinuousAt (fun x ↦ x - 1 / δ - 1) s).congr
      (eventually_of_mem (Ioi_mem_nhds hts) fun x hx ↦ ?_)
    simp only [greenPeriodicZero_def, ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)]
  · refine (by fun_prop : ContinuousAt (fun x ↦ x - 1 / δ) s).congr
      (eventually_of_mem (Iio_mem_nhds hst) fun x hx ↦ ?_)
    simp only [greenPeriodicZero_def, ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hx) h]

/-- BVP-uniqueness proof of off-diagonal reflection antisymmetry for `greenPeriodic` when
$M \neq 0$ and $\delta \neq M$. -/
theorem greenPeriodic_symm_of_bvp {M δ : ℝ} (hM : M ≠ 0) (hδM : δ ≠ M) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hne : t ≠ s) :
    greenPeriodic δ M t s = -greenPeriodic (-δ) (-M) (1 - t) (1 - s) := by
  have hint : ∀ (d m x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → ∀ φ : C(Set.Icc (0 : ℝ) 1, ℝ),
      IntervalIntegrable
        (fun y ↦ greenPeriodic d m x y * φ (Set.projIcc 0 1 zero_le_one y)) volume 0 1 :=
    fun d m x hx φ ↦
      ((((φ.continuous.comp continuous_projIcc).const_mul
        ((d / (m - d)) * (Real.exp (-m * x) / (1 - Real.exp (-m))))).intervalIntegrable 0 1).add
        (intervalIntegrable_greenHomPeriodic_mul m x hx φ)).congr
        fun _ _ ↦ by rw [greenPeriodic_def, add_mul]; rfl
  exact periodic_green_symm_of_bvp hδM (greenPeriodic δ M) (greenPeriodic (-δ) (-M))
    (fun σ ↦ (existsUnique_periodicNonlocalSol_of_ne_zero hM hδM σ).1)
    (fun τ ↦ (existsUnique_periodicNonlocalSol_of_ne_zero (neg_ne_zero.mpr hM)
      (fun h ↦ hδM (by linarith)) τ).1)
    (hint δ M) (hint (-δ) (-M))
    (fun x _ _ _ hxy ↦ (continuousAt_greenPeriodic_of_ne δ M x hxy).continuousWithinAt)
    (fun x _ _ _ hxy ↦ (continuousAt_greenPeriodic_of_ne (-δ) (-M) x hxy).continuousWithinAt)
    ht hs hne

/-- BVP-uniqueness proof of off-diagonal reflection antisymmetry for `greenPeriodicZero` in the
degenerate eigenvalue case $M = 0$, $\delta \neq 0$. -/
theorem greenPeriodicZero_symm_of_bvp {δ : ℝ} (hδ : δ ≠ 0) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hne : t ≠ s) :
    greenPeriodicZero δ t s = -greenPeriodicZero (-δ) (1 - t) (1 - s) :=
  periodic_green_symm_of_bvp hδ (greenPeriodicZero δ) (greenPeriodicZero (-δ))
    (fun σ ↦ (existsUnique_periodicNonlocalSol_zero hδ σ).1)
    (fun τ ↦ by
      simpa only [neg_zero] using
        (existsUnique_periodicNonlocalSol_zero (neg_ne_zero.mpr hδ) τ).1)
    (fun x hx φ ↦ (intervalIntegrable_greenPeriodicZero_left δ x hx.1 φ).trans
      (intervalIntegrable_greenPeriodicZero_right δ x hx.2 φ))
    (fun x hx φ ↦ (intervalIntegrable_greenPeriodicZero_left (-δ) x hx.1 φ).trans
      (intervalIntegrable_greenPeriodicZero_right (-δ) x hx.2 φ))
    (fun x _ _ _ hxy ↦ (continuousAt_greenPeriodicZero_of_ne δ x hxy).continuousWithinAt)
    (fun x _ _ _ hxy ↦ (continuousAt_greenPeriodicZero_of_ne (-δ) x hxy).continuousWithinAt)
    ht hs hne

/-! ### 6. Sufficiency vs. Non-Necessity of the Comparison Hypotheses for `M > 0` -/

/-- `periodicIntegralFunctional` is a positive continuous linear functional on
$C([0, 1], \mathbb{R})$. -/
theorem periodicIntegralFunctional_nonneg {u : C(Set.Icc (0 : ℝ) 1, ℝ)} (hu : 0 ≤ u) :
    0 ≤ periodicIntegralFunctional u := by
  rw [periodicIntegralFunctional_apply]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ hu _

/-- For $M > 0$, the abstract comparison hypotheses hold on $0 \le \delta < M$ (yielding
$0 < g_M(t, s) \le G(t, s, \delta, M)$ on $[0, 1]^2$), whereas on the nonempty negative interval
$[M / (1 - e^M), 0)$ the sign hypothesis $\delta \omega_1(t) \ge 0$ fails everywhere while
$G(t, s, \delta, M) > 0$ still holds on all of $[0, 1]^2$. -/
theorem periodic_comparison_sufficient_not_necessary {M : ℝ} (hM : 0 < M) :
    (∀ u : C(Set.Icc (0 : ℝ) 1, ℝ), 0 ≤ u → 0 ≤ periodicIntegralFunctional u) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ < M →
      δ * periodicIntegralFunctional
          (restrictCont
            (ODE.contDiff_omegaBasis periodicOp M periodicBC 0).continuous.continuousOn) < 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ δ * omegaPeriodic M t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        0 < greenHomPeriodic M t s ∧ greenHomPeriodic M t s ≤ greenPeriodic δ M t s)) ∧
    (M / (1 - Real.exp M) < 0 ∧
      ∀ δ : ℝ, M / (1 - Real.exp M) ≤ δ → δ < 0 →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, δ * omegaPeriodic M t < 0) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < greenPeriodic δ M t s)) := by
  have hexp_neg : Real.exp (-M) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hω_pos : ∀ t : ℝ, 0 < omegaPeriodic M t := fun t ↦ by
    rw [omegaPeriodic_def]
    exact div_pos (Real.exp_pos _) (sub_pos.mpr hexp_neg)
  refine ⟨fun _ hu ↦ periodicIntegralFunctional_nonneg hu, ?_, ?_⟩
  · intro δ hδ0 hδM
    refine ⟨?_, fun t _ ↦ mul_nonneg hδ0 (hω_pos t).le, fun t _ s _ ↦ ?_⟩
    · rw [periodicIntegralFunctional_omegaBasis hM.ne', mul_one_div, div_lt_one hM]
      exact hδM
    · refine ⟨greenHomPeriodic_pos hM t s, ?_⟩
      rw [greenPeriodic_def, ← omegaPeriodic_def]
      have hnonneg : 0 ≤ (δ / (M - δ)) * omegaPeriodic M t :=
        mul_nonneg (div_nonneg hδ0 (sub_pos.mpr hδM).le) (hω_pos t).le
      linarith
  · refine ⟨div_neg_of_pos_of_neg hM (sub_neg.mpr (Real.one_lt_exp_iff.mpr hM)),
      fun δ hlow hδ_neg ↦ ⟨fun t _ ↦ mul_neg_of_neg_of_pos hδ_neg (hω_pos t), ?_⟩⟩
    have hδM : δ < M := hδ_neg.trans hM
    exact (greenPeriodic_pos_iff_of_pos hM hδM.ne).mpr ⟨hlow, hδM⟩

end Papers.arxiv_2107_05006

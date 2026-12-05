module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Chung, Justin Krueger, Honghu Liu,
   "Least-Squares Finite Element Method for Ordinary Differential Equations", arXiv:2109.15133,
   https://arxiv.org/abs/2109.15133. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Analytical ODE Benchmarks and Kronecker-Product Linear Normal Equations

Formalization of the motivating unstable linear initial-value problem, the scalar linear and
nonlinear benchmark initial-value problems (exponential decay, logistic growth, and
Michaelis–Menten enzyme kinetics), and the Kronecker-product continuous least-squares normal
equations for `n`-dimensional nonhomogeneous linear ODE systems from Matthias Chung, Justin
Krueger, and Honghu Liu, *Least-Squares Finite Element Method for Ordinary Differential Equations*
(`arXiv:2109.15133v1`).

## Main declarations

* Motivating unstable linear IVP and perturbation amplification:
  `motivatingLinearField`, `hasDerivAt_exp_neg_motivatingLinearField`,
  `motivatingLinearField_ivp_exact`, `motivatingLinearField_ivp_iff`,
  `motivatingLinearField_perturbed_iff`, `motivatingLinearField_perturbation_sub`.
* Scalar analytical benchmarks (linear decay, logistic growth, and Michaelis–Menten kinetics):
  `linearDecay_ivp_iff`, `logisticExactSol`, `logisticExactSol_pos`, `logisticExactSol_lt_one`,
  `hasDerivAt_logisticExactSol`, `logistic_ivp_iff`, `michaelisMentenField`,
  `michaelisMentenImplicit`, `michaelisMenten_ivp_iff`, `strictMonoOn_michaelisMentenImplicit`,
  `surjOn_michaelisMentenImplicit`, `existsUnique_pos_michaelisMentenImplicit`,
  `michaelisMentenSol`, `michaelisMentenSol_pos`, `michaelisMentenImplicit_michaelisMentenSol`,
  `michaelisMentenSol_zero`, `hasDerivAt_michaelisMentenSol`, `michaelisMentenSol_unique`.
* Kronecker-product finite element trial space and linear normal equations:
  `basisRowMatrix`, `kroneckerBasisMatrix`, `linearTrialMatrix`, `linearTrialFun`,
  `hasDerivAt_linearTrialFun`, `linearResidualMatrix`, `linearResidualVec`,
  `linearResidualVec_eq`, `linearGramQ`, `linearRhsP`, `linearInitR`, `linearNormalMatrix`,
  `linearNormalRhs`, `linearLsfemObjective`, `linearLsfemObjective_eq_quadratic`,
  `isSymm_linearNormalMatrix`, `posSemidef_linearNormalMatrix`,
  `forall_linearLsfemObjective_le_iff_normalEq`,
  `forall_linearLsfemObjective_le_iff_eq_inv_mulVec`, `existsUnique_min_linearLsfemObjective`,
  `linearTrialFun_eq_of_forall_linearLsfemObjective_le`, `posDef_linearNormalMatrix`,
  `isUnit_det_linearNormalMatrix`, `discreteQuadratureObjective`,
  `discreteQuadratureObjective_def`, `discreteQuadratureObjective_nonneg`,
  `discreteQuadratureObjective_eq_zero_iff`.

## Source correspondence

`lsfem_arXiv.tex` (`arXiv:2109.15133v1`):
* Section 1 (`\label{sec:intro}`, lines 171–188): motivating linear IVP `y' = y - 2 e^{-t}`,
  `y(0) = 1`, exact solution `e^{-t}`, and exponential deviation amplification `e^{t - s} ε` for
  `t ≥ s` (`motivatingLinearField`, `motivatingLinearField_ivp_exact`,
  `motivatingLinearField_ivp_iff`, `motivatingLinearField_perturbed_iff`,
  `motivatingLinearField_perturbation_sub`).
* Section 4 (`\label{alg:lsfem}`, line 746; lines 771, 781): discrete quadrature objective
  `\mathcal{J}(x)` (`discreteQuadratureObjective`, `discreteQuadratureObjective_def`,
  `discreteQuadratureObjective_nonneg`, `discreteQuadratureObjective_eq_zero_iff`), scalar decay
  `y' = -y`, `y(0) = 1` (`linearDecay_ivp_iff`), and logistic growth `y' = y (1 - y)`,
  `y(0) = 1 / 10` (`logisticExactSol`, `hasDerivAt_logisticExactSol`, `logistic_ivp_iff`).
* Section 4 (`\label{eq:nonhonmo}`, lines 792–821): Kronecker-product finite element trial
  representation `(\phi(t)^\top \otimes I_n) x`, residual matrix `Z(t)`, Gram matrix `Q`, load
  vector `p`, initial trace matrix `R`, least-squares objective, normal equations
  `(Q + R^\top R) x_* = p + R^\top g`, closed-form optimal solution, and positive definiteness
  under basis linear independence (`basisRowMatrix`, `kroneckerBasisMatrix`,
  `linearTrialMatrix`, `linearTrialFun`, `linearResidualMatrix`, `linearResidualVec`,
  `linearGramQ`, `linearRhsP`, `linearInitR`, `linearNormalMatrix`, `linearNormalRhs`,
  `linearLsfemObjective`, `linearLsfemObjective_eq_quadratic`, `isSymm_linearNormalMatrix`,
  `posSemidef_linearNormalMatrix`, `forall_linearLsfemObjective_le_iff_normalEq`,
  `forall_linearLsfemObjective_le_iff_eq_inv_mulVec`, `existsUnique_min_linearLsfemObjective`,
  `linearTrialFun_eq_of_forall_linearLsfemObjective_le`, `posDef_linearNormalMatrix`,
  `isUnit_det_linearNormalMatrix`).
* Section 4 (`\label{eq:kinetics}`, lines 835–840): Michaelis–Menten enzyme kinetics
  `y' = -y / (K_m + y)`, `y(0) = 1`, implicit relation `y + K_m \ln y = 1 - t`, and global
  implicit solution (`michaelisMentenField`, `michaelisMentenImplicit`,
  `michaelisMenten_ivp_iff`, `strictMonoOn_michaelisMentenImplicit`,
  `surjOn_michaelisMentenImplicit`, `existsUnique_pos_michaelisMentenImplicit`,
  `michaelisMentenSol`, `michaelisMentenSol_pos`, `michaelisMentenImplicit_michaelisMentenSol`,
  `michaelisMentenSol_zero`, `hasDerivAt_michaelisMentenSol`, `michaelisMentenSol_unique`).

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped Topology

namespace Papers.arxiv_2109_15133

/-! ### Private Calculus Helpers for Scalar and Vector ODE Uniqueness -/

private lemma le_of_hasDerivWithinAt_nonpos_Icc {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hf' : ∀ x ∈ Set.Icc a b, f' x ≤ 0) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    f t ≤ f a := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact le_rfl
  · have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
    have hcont : ContinuousOn f (Set.Icc a t) :=
      fun x hx ↦ ((hf x (hsub hx)).mono hsub).continuousWithinAt
    have hder : ∀ x ∈ Set.Ioo a t, HasDerivAt f (f' x) x := fun x hx ↦
      (hf x (hsub (Set.Ioo_subset_Icc_self hx))).hasDerivAt
        (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hat hcont hder
    have hneg : f' c ≤ 0 := hf' c (hsub (Set.Ioo_subset_Icc_self hc))
    rw [eq_div_iff (sub_ne_zero.mpr hat.ne')] at hslope
    nlinarith [sub_pos.mpr hat]

private lemma eq_of_hasDerivWithinAt_zero_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f 0 (Set.Icc a b) x) {t : ℝ}
    (ht : t ∈ Set.Icc a b) : f t = f a := by
  have hle : f t ≤ f a := le_of_hasDerivWithinAt_nonpos_Icc hf (fun _ _ ↦ le_rfl) ht
  have hge : -f t ≤ -f a :=
    le_of_hasDerivWithinAt_nonpos_Icc (f := fun x ↦ -f x) (f' := fun _ ↦ 0)
      (fun x hx ↦ by simpa using (hf x hx).fun_neg) (fun _ _ ↦ le_rfl) ht
  linarith

private lemma eq_of_hasDerivWithinAt_zero_Ici {f : ℝ → ℝ} {s : ℝ}
    (hf : ∀ x ∈ Set.Ici s, HasDerivWithinAt f 0 (Set.Ici s) x) {t : ℝ}
    (ht : t ∈ Set.Ici s) : f t = f s :=
  eq_of_hasDerivWithinAt_zero_Icc
    (fun x hx ↦ (hf x (hx.1 : s ≤ x)).mono (fun _ hz ↦ hz.1))
    ⟨ht, le_rfl⟩

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
  convert (hasDerivAt_id' t).fun_neg.exp using 1
  ring

private lemma hasDerivAt_exp_const_mul (c t : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (c * τ)) (c * Real.exp (c * t)) t := by
  convert ((hasDerivAt_id' t).const_mul c).exp using 1
  ring

private lemma eq_zero_of_hasDerivWithinAt_linear_Icc {u a : ℝ → ℝ} {t₀ T : ℝ}
    (hu0 : u t₀ = 0) (ha : ContinuousOn a (Set.Icc t₀ T))
    (hu : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt u (a t * u t) (Set.Icc t₀ T) t) :
    ∀ t ∈ Set.Icc t₀ T, u t = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  let K : ℝ := |C| + 1
  let E : ℝ → ℝ := fun t ↦ Real.exp (-2 * K * t) * (u t) ^ 2
  let E' : ℝ → ℝ := fun t ↦ 2 * Real.exp (-2 * K * t) * (a t - K) * (u t) ^ 2
  have hE : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt E (E' t) (Set.Icc t₀ T) t := by
    intro t ht_mem
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (-2 * K * τ))
        ((-2 * K) * Real.exp (-2 * K * t)) (Set.Icc t₀ T) t :=
      (hasDerivAt_exp_const_mul (-2 * K) t).hasDerivWithinAt
    have husq : HasDerivWithinAt (fun τ ↦ (u τ) ^ 2) (2 * u t * (a t * u t)) (Set.Icc t₀ T) t := by
      convert (hu t ht_mem).fun_pow 2 using 1
      ring
    convert hexp.fun_mul husq using 1
    dsimp [E']
    ring
  have hE_nonpos : ∀ t ∈ Set.Icc t₀ T, E' t ≤ 0 := by
    intro t ht_mem
    have ha_le : a t ≤ K := by
      have hnorm := hC t ht_mem
      rw [Real.norm_eq_abs] at hnorm
      linarith [le_abs_self (a t), le_abs_self C]
    have hexp_pos : 0 ≤ 2 * Real.exp (-2 * K * t) := by positivity
    have hsq_nonneg : 0 ≤ (u t) ^ 2 := sq_nonneg (u t)
    have hdiff_nonpos : a t - K ≤ 0 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hexp_pos hdiff_nonpos)
      hsq_nonneg
  intro t ht_mem
  have hle : E t ≤ E t₀ := le_of_hasDerivWithinAt_nonpos_Icc hE hE_nonpos ht_mem
  have hE0 : E t₀ = 0 := by simp [E, hu0]
  have hEnonneg : 0 ≤ E t := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hEeq : E t = 0 := le_antisymm (hle.trans_eq hE0) hEnonneg
  rcases mul_eq_zero.mp hEeq with hexp0 | hsq0
  · exact absurd hexp0 (Real.exp_pos _).ne'
  · exact sq_eq_zero_iff.mp hsq0

/-! ### 1. Motivating Unstable Linear Initial-Value Problem -/

section MotivatingLinearIVP

/-- Right-hand side `f(t, y) = y - 2 e^{-t}` of the motivating unstable scalar linear ODE. -/
noncomputable def motivatingLinearField (t y : ℝ) : ℝ :=
  y - 2 * Real.exp (-t)

/-- Definitional expansion of `motivatingLinearField`. -/
theorem motivatingLinearField_def :
    motivatingLinearField = fun t y ↦ y - 2 * Real.exp (-t) := by rfl

@[simp, grind =]
theorem motivatingLinearField_apply (t y : ℝ) :
    motivatingLinearField t y = y - 2 * Real.exp (-t) := by rfl

/-- The decaying exponential `t ↦ e^{-t}` satisfies `(e^{-t})' = motivatingLinearField t (e^{-t})`
at every `t : ℝ`. -/
theorem hasDerivAt_exp_neg_motivatingLinearField (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-s)) (motivatingLinearField t (Real.exp (-t))) t := by
  convert hasDerivAt_exp_neg t using 1
  rw [motivatingLinearField_apply]
  ring

/-- The function `t ↦ e^{-t}` satisfies both the initial condition `e^{-0} = 1` and the ODE
`y'(t) = motivatingLinearField t (y(t))` on all of `ℝ`. -/
theorem motivatingLinearField_ivp_exact :
    Real.exp (-(0 : ℝ)) = 1 ∧
      ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (-s)) (motivatingLinearField t (Real.exp (-t))) t :=
  ⟨by simp, hasDerivAt_exp_neg_motivatingLinearField⟩

/-- Exact perturbation characterization on `[s, ∞)`: a function `yHat : ℝ → ℝ` satisfies
`yHat s = e^{-s} + ε` and `yHat' = yHat - 2 e^{-t}` within `[s, ∞)` if and only if
`yHat t = e^{-t} + e^{t - s} ε` for all `t ≥ s`. -/
theorem motivatingLinearField_perturbed_iff (s ε : ℝ) (yHat : ℝ → ℝ) :
    (yHat s = Real.exp (-s) + ε ∧
        ∀ t ∈ Set.Ici s, HasDerivWithinAt yHat (motivatingLinearField t (yHat t)) (Set.Ici s) t) ↔
      ∀ t ∈ Set.Ici s, yHat t = Real.exp (-t) + Real.exp (t - s) * ε := by
  constructor
  · rintro ⟨hys, hderiv⟩ t ht
    let w : ℝ → ℝ := fun τ ↦ Real.exp (-τ) * (yHat τ - Real.exp (-τ))
    have hw_deriv : ∀ τ ∈ Set.Ici s, HasDerivWithinAt w 0 (Set.Ici s) τ := by
      intro τ hτ
      have h1 := (hasDerivAt_exp_neg τ).hasDerivWithinAt (s := Set.Ici s)
      have h2 := (hderiv τ hτ).fun_sub ((hasDerivAt_exp_neg τ).hasDerivWithinAt (s := Set.Ici s))
      convert h1.fun_mul h2 using 1
      rw [motivatingLinearField_apply]
      ring
    have hconst : w t = w s := eq_of_hasDerivWithinAt_zero_Ici hw_deriv ht
    have hws : w s = Real.exp (-s) * ε := by simp [w, hys]
    have hwt : Real.exp (-t) * (yHat t - Real.exp (-t)) = Real.exp (-s) * ε := hconst.trans hws
    have hmul := congrArg (fun z ↦ Real.exp t * z) hwt
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      ← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg] at hmul
    linarith
  · intro hsol
    refine ⟨?_, fun t ht ↦ ?_⟩
    · have hs := hsol s (Set.mem_Ici.mpr le_rfl)
      simpa using hs
    · let g : ℝ → ℝ := fun τ ↦ Real.exp (-τ) + Real.exp (τ - s) * ε
      have hg : HasDerivAt g (motivatingLinearField t (g t)) t := by
        have hexp_shift : HasDerivAt (fun τ ↦ Real.exp (τ - s) * ε) (Real.exp (t - s) * ε) t := by
          convert ((hasDerivAt_id' t).sub_const s).exp.mul_const ε using 1
          ring
        convert (hasDerivAt_exp_neg t).fun_add hexp_shift using 1
        simp only [g, motivatingLinearField_apply]
        ring
      have hgt : motivatingLinearField t (g t) = motivatingLinearField t (yHat t) := by
        rw [hsol t ht]
      rw [hgt] at hg
      exact hg.hasDerivWithinAt.congr hsol (hsol t ht)

/-- Pointwise exponential amplification of an initial perturbation `ε` at time `s`: any solution
`yHat` on `[s, ∞)` with `yHat s = e^{-s} + ε` deviates from `e^{-t}` by `e^{t - s} ε`. -/
theorem motivatingLinearField_perturbation_sub {s ε : ℝ} {yHat : ℝ → ℝ}
    (hys : yHat s = Real.exp (-s) + ε)
    (hderiv : ∀ t ∈ Set.Ici s,
      HasDerivWithinAt yHat (motivatingLinearField t (yHat t)) (Set.Ici s) t)
    {t : ℝ} (ht : t ∈ Set.Ici s) :
    yHat t - Real.exp (-t) = Real.exp (t - s) * ε := by
  have h := (motivatingLinearField_perturbed_iff s ε yHat).mp ⟨hys, hderiv⟩ t ht
  linarith

/-- Uniqueness characterization of the motivating linear IVP on `[0, T]` (`0 ≤ T`): `y` solves
`y(0) = 1` and `y' = y - 2 e^{-t}` on `[0, T]` if and only if `y(t) = e^{-t}` for all
`t ∈ [0, T]`. -/
theorem motivatingLinearField_ivp_iff {T : ℝ} (hT : 0 ≤ T) (y : ℝ → ℝ) :
    (y 0 = 1 ∧
        ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (motivatingLinearField t (y t)) (Set.Icc 0 T) t) ↔
      ∀ t ∈ Set.Icc 0 T, y t = Real.exp (-t) := by
  constructor
  · rintro ⟨hy0, hderiv⟩ t ht
    let u : ℝ → ℝ := fun τ ↦ y τ - Real.exp (-τ)
    have hu0 : u 0 = 0 := by simp [u, hy0]
    have hu_deriv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt u (1 * u τ) (Set.Icc 0 T) τ := by
      intro τ hτ
      convert (hderiv τ hτ).fun_sub
        ((hasDerivAt_exp_neg τ).hasDerivWithinAt (s := Set.Icc 0 T)) using 1
      simp only [u, motivatingLinearField_apply]
      ring
    have hu_zero := eq_zero_of_hasDerivWithinAt_linear_Icc hu0 continuousOn_const hu_deriv t ht
    linarith [show y t - Real.exp (-t) = 0 from hu_zero]
  · intro hsol
    refine ⟨?_, fun t ht ↦ ?_⟩
    · simpa using hsol 0 ⟨le_rfl, hT⟩
    · have hg := (hasDerivAt_exp_neg_motivatingLinearField t).hasDerivWithinAt (s := Set.Icc 0 T)
      rw [← hsol t ht] at hg
      exact hg.congr hsol (hsol t ht)

end MotivatingLinearIVP

/-! ### 2. Scalar Analytical ODE Benchmarks -/

section ScalarBenchmarks

/-- Uniqueness characterization of the linear decay initial-value problem `y' = -y`, `y(0) = 1`
on `[0, T]` (`0 ≤ T`). -/
theorem linearDecay_ivp_iff {T : ℝ} (hT : 0 ≤ T) (y : ℝ → ℝ) :
    (y 0 = 1 ∧ ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (-y t) (Set.Icc 0 T) t) ↔
      ∀ t ∈ Set.Icc 0 T, y t = Real.exp (-t) := by
  constructor
  · rintro ⟨hy0, hderiv⟩ t ht
    let u : ℝ → ℝ := fun τ ↦ y τ - Real.exp (-τ)
    have hu0 : u 0 = 0 := by simp [u, hy0]
    have hu_deriv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt u ((-1) * u τ) (Set.Icc 0 T) τ := by
      intro τ hτ
      convert (hderiv τ hτ).fun_sub
        ((hasDerivAt_exp_neg τ).hasDerivWithinAt (s := Set.Icc 0 T)) using 1
      simp only [u]
      ring
    have hu_zero := eq_zero_of_hasDerivWithinAt_linear_Icc hu0 continuousOn_const hu_deriv t ht
    linarith [show y t - Real.exp (-t) = 0 from hu_zero]
  · intro hsol
    refine ⟨by simpa using hsol 0 ⟨le_rfl, hT⟩, fun t ht ↦ ?_⟩
    have hg : HasDerivWithinAt (fun τ ↦ Real.exp (-τ)) (-y t) (Set.Icc 0 T) t := by
      simpa [hsol t ht] using (hasDerivAt_exp_neg t).hasDerivWithinAt (s := Set.Icc 0 T)
    exact hg.congr hsol (hsol t ht)

/-- Exact solution `y(t) = 1 / (1 + 9 e^{-t})` of the logistic initial-value problem
`y' = y (1 - y)` with `y(0) = 1 / 10`. -/
noncomputable def logisticExactSol (t : ℝ) : ℝ :=
  1 / (1 + 9 * Real.exp (-t))

/-- Definitional expansion of `logisticExactSol`. -/
theorem logisticExactSol_def (t : ℝ) :
    logisticExactSol t = 1 / (1 + 9 * Real.exp (-t)) := by rfl

@[simp, grind =]
theorem logisticExactSol_zero : logisticExactSol 0 = 1 / 10 := by
  rw [logisticExactSol_def]
  norm_num

/-- Strict positivity `0 < logisticExactSol t` for every `t : ℝ`. -/
theorem logisticExactSol_pos (t : ℝ) : 0 < logisticExactSol t := by
  rw [logisticExactSol_def]
  have hden : 0 < 1 + 9 * Real.exp (-t) := by positivity
  exact div_pos zero_lt_one hden

/-- Strict upper bound `logisticExactSol t < 1` for every `t : ℝ`. -/
theorem logisticExactSol_lt_one (t : ℝ) : logisticExactSol t < 1 := by
  rw [logisticExactSol_def, div_lt_one (by positivity)]
  have hexp : 0 < 9 * Real.exp (-t) := by positivity
  linarith

/-- At every `t : ℝ`, `logisticExactSol` satisfies the logistic ODE
`y'(t) = y(t) (1 - y(t))`. -/
theorem hasDerivAt_logisticExactSol (t : ℝ) :
    HasDerivAt logisticExactSol (logisticExactSol t * (1 - logisticExactSol t)) t := by
  have hden_pos : 0 < 1 + 9 * Real.exp (-t) := by positivity
  have hden_ne : 1 + 9 * Real.exp (-t) ≠ 0 := hden_pos.ne'
  have hden_deriv : HasDerivAt (fun s ↦ 1 + 9 * Real.exp (-s)) (-9 * Real.exp (-t)) t := by
    convert ((hasDerivAt_exp_neg t).const_mul 9).const_add 1 using 1
    ring
  have hinv : HasDerivAt (fun s ↦ (1 + 9 * Real.exp (-s))⁻¹)
      (-(-9 * Real.exp (-t)) / (1 + 9 * Real.exp (-t)) ^ 2) t :=
    hden_deriv.fun_inv hden_ne
  have heq : (fun s ↦ (1 + 9 * Real.exp (-s))⁻¹) = logisticExactSol := by
    ext s
    simp [logisticExactSol_def, one_div]
  rw [heq] at hinv
  convert hinv using 1
  rw [logisticExactSol_def]
  field_simp
  ring

/-- Uniqueness characterization of the logistic growth initial-value problem `y' = y (1 - y)`,
`y(0) = 1 / 10` on `[0, T]` (`0 ≤ T`). -/
theorem logistic_ivp_iff {T : ℝ} (hT : 0 ≤ T) (y : ℝ → ℝ) :
    (y 0 = 1 / 10 ∧
        ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (y t * (1 - y t)) (Set.Icc 0 T) t) ↔
      ∀ t ∈ Set.Icc 0 T, y t = logisticExactSol t := by
  constructor
  · rintro ⟨hy0, hderiv⟩ t ht
    let u : ℝ → ℝ := fun τ ↦ y τ - logisticExactSol τ
    let a : ℝ → ℝ := fun τ ↦ 1 - y τ - logisticExactSol τ
    have hu0 : u 0 = 0 := by simp [u, hy0]
    have hy_cont : ContinuousOn y (Set.Icc 0 T) :=
      fun τ hτ ↦ (hderiv τ hτ).continuousWithinAt
    have hlog_cont : ContinuousOn logisticExactSol (Set.Icc 0 T) :=
      fun τ _ ↦ (hasDerivAt_logisticExactSol τ).continuousAt.continuousWithinAt
    have ha_cont : ContinuousOn a (Set.Icc 0 T) :=
      (continuousOn_const.sub hy_cont).sub hlog_cont
    have hu_deriv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt u (a τ * u τ) (Set.Icc 0 T) τ := by
      intro τ hτ
      have h1 := hderiv τ hτ
      have h2 := (hasDerivAt_logisticExactSol τ).hasDerivWithinAt (s := Set.Icc 0 T)
      convert h1.fun_sub h2 using 1
      dsimp [a, u]
      ring
    have hu_zero := eq_zero_of_hasDerivWithinAt_linear_Icc hu0 ha_cont hu_deriv t ht
    linarith [show y t - logisticExactSol t = 0 from hu_zero]
  · intro hsol
    refine ⟨by simpa using hsol 0 ⟨le_rfl, hT⟩, fun t ht ↦ ?_⟩
    have hg : HasDerivWithinAt logisticExactSol (y t * (1 - y t)) (Set.Icc 0 T) t := by
      simpa [hsol t ht] using (hasDerivAt_logisticExactSol t).hasDerivWithinAt (s := Set.Icc 0 T)
    exact hg.congr hsol (hsol t ht)

/-- Vector field `f(y) = -y / (Km + y)` of the Michaelis–Menten enzyme kinetics model. -/
noncomputable def michaelisMentenField (Km y : ℝ) : ℝ :=
  -y / (Km + y)

/-- Definitional expansion of `michaelisMentenField`. -/
theorem michaelisMentenField_def (Km y : ℝ) :
    michaelisMentenField Km y = -y / (Km + y) := by rfl

@[simp, grind =]
theorem michaelisMentenField_apply (Km y : ℝ) :
    michaelisMentenField Km y = -y / (Km + y) := by rfl

/-- Implicit concentration functional `Φ(y) = y + Km * ln y` for the Michaelis–Menten kinetics
equation. -/
noncomputable def michaelisMentenImplicit (Km y : ℝ) : ℝ :=
  y + Km * Real.log y

/-- Definitional expansion of `michaelisMentenImplicit`. -/
theorem michaelisMentenImplicit_def (Km y : ℝ) :
    michaelisMentenImplicit Km y = y + Km * Real.log y := by rfl

@[simp, grind =]
theorem michaelisMentenImplicit_one (Km : ℝ) :
    michaelisMentenImplicit Km 1 = 1 := by
  simp [michaelisMentenImplicit_def]

private lemma hasDerivAt_michaelisMentenImplicit {Km y : ℝ} (hy : 0 < y) :
    HasDerivAt (michaelisMentenImplicit Km) ((Km + y) / y) y := by
  have hy_ne : y ≠ 0 := hy.ne'
  have hlog : HasDerivAt (fun u ↦ Km * Real.log u) (Km * y⁻¹) y :=
    (Real.hasDerivAt_log hy_ne).const_mul Km
  have hsum : HasDerivAt (michaelisMentenImplicit Km) (1 + Km * y⁻¹) y := by
    have heq : michaelisMentenImplicit Km = fun u ↦ u + Km * Real.log u := by
      ext u
      exact michaelisMentenImplicit_def Km u
    rw [heq]
    exact (hasDerivAt_id y).fun_add hlog
  convert hsum using 1
  field_simp
  ring

/-- Implicit-solution characterization for the Michaelis–Menten initial-value problem on `[0, T]`
(`0 ≤ T`, `0 < Km`): a positive function `y : ℝ → ℝ` with `y(0) = 1` that is differentiable within
`[0, T]` satisfies `y'(t) = -y(t) / (Km + y(t))` on `[0, T]` if and only if
`michaelisMentenImplicit Km (y t) = 1 - t` for every `t ∈ [0, T]`. -/
theorem michaelisMenten_ivp_iff {Km T : ℝ} (hKm : 0 < Km) (hT : 0 ≤ T) {y : ℝ → ℝ}
    (hy0 : y 0 = 1)
    (hdiff : ∀ t ∈ Set.Icc 0 T, DifferentiableWithinAt ℝ y (Set.Icc 0 T) t)
    (hpos : ∀ t ∈ Set.Icc 0 T, 0 < y t) :
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (michaelisMentenField Km (y t)) (Set.Icc 0 T) t) ↔
      ∀ t ∈ Set.Icc 0 T, michaelisMentenImplicit Km (y t) = 1 - t := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp only [Set.Icc_self, Set.mem_singleton_iff, forall_eq, hy0, michaelisMentenImplicit_one,
      sub_zero, iff_true]
    rw [← hasDerivWithinAt_sdiff_singleton, Set.sdiff_self, hasDerivWithinAt_iff_tendsto]
    simp
  · constructor
    · intro hderiv t ht
      let g : ℝ → ℝ := fun s ↦ michaelisMentenImplicit Km (y s) + s
      have hg_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt g 0 (Set.Icc 0 T) s := by
        intro s hs
        have hys : 0 < y s := hpos s hs
        have hKm_y : Km + y s ≠ 0 := (add_pos hKm hys).ne'
        have hy_ne : y s ≠ 0 := hys.ne'
        have hcomp : HasDerivWithinAt (fun τ ↦ michaelisMentenImplicit Km (y τ))
            (((Km + y s) / y s) * michaelisMentenField Km (y s)) (Set.Icc 0 T) s :=
          (hasDerivAt_michaelisMentenImplicit (Km := Km) hys).comp_hasDerivWithinAt s (hderiv s hs)
        have hadd : HasDerivWithinAt g
            (((Km + y s) / y s) * michaelisMentenField Km (y s) + 1) (Set.Icc 0 T) s :=
          hcomp.fun_add ((hasDerivAt_id s).hasDerivWithinAt (s := Set.Icc 0 T))
        convert hadd using 1
        rw [michaelisMentenField_apply]
        field_simp
        ring
      have hconst := eq_of_hasDerivWithinAt_zero_Icc hg_deriv ht
      have hg0 : g 0 = 1 := by simp [g, hy0]
      dsimp [g] at hconst
      linarith
    · intro himp t ht
      have hyt : 0 < y t := hpos t ht
      have hKm_y : Km + y t ≠ 0 := (add_pos hKm hyt).ne'
      have hy_ne : y t ≠ 0 := hyt.ne'
      have hyd : HasDerivWithinAt y (derivWithin y (Set.Icc 0 T) t) (Set.Icc 0 T) t :=
        (hdiff t ht).hasDerivWithinAt
      have hcomp : HasDerivWithinAt (fun s ↦ michaelisMentenImplicit Km (y s))
          (((Km + y t) / y t) * derivWithin y (Set.Icc 0 T) t) (Set.Icc 0 T) t :=
        (hasDerivAt_michaelisMentenImplicit (Km := Km) hyt).comp_hasDerivWithinAt t hyd
      have hrhs : HasDerivWithinAt (fun s ↦ 1 - s) (-1) (Set.Icc 0 T) t := by
        simpa using ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt (s := Set.Icc 0 T)
      have hcomp' : HasDerivWithinAt (fun s ↦ michaelisMentenImplicit Km (y s)) (-1)
          (Set.Icc 0 T) t :=
        hrhs.congr (fun s hs ↦ himp s hs) (himp t ht)
      have heq := (uniqueDiffOn_Icc hT_pos t ht).eq_deriv _ hcomp hcomp'
      have hd_eq : derivWithin y (Set.Icc 0 T) t = michaelisMentenField Km (y t) := by
        rw [michaelisMentenField_apply]
        have hmul : (Km + y t) * derivWithin y (Set.Icc 0 T) t = -y t := by
          field_simp at heq
          linarith
        exact (eq_div_iff hKm_y).mpr (by linarith)
      rwa [hd_eq] at hyd

/-- Strict monotonicity of `michaelisMentenImplicit Km` on `(0, ∞)` for `0 < Km`. -/
theorem strictMonoOn_michaelisMentenImplicit {Km : ℝ} (hKm : 0 < Km) :
    StrictMonoOn (michaelisMentenImplicit Km) (Set.Ioi 0) := by
  intro a ha b hb hab
  rw [michaelisMentenImplicit_def, michaelisMentenImplicit_def]
  have hlog : Real.log a < Real.log b := Real.log_lt_log ha hab
  have hmul : Km * Real.log a < Km * Real.log b := mul_lt_mul_of_pos_left hlog hKm
  linarith

/-- Surjectivity of `michaelisMentenImplicit Km` from `(0, ∞)` onto `ℝ` for `0 < Km`. -/
theorem surjOn_michaelisMentenImplicit {Km : ℝ} (hKm : 0 < Km) :
    Set.SurjOn (michaelisMentenImplicit Km) (Set.Ioi 0) Set.univ := by
  intro c _
  let u : ℝ := min 0 ((c - 1) / Km)
  let v : ℝ := max 0 (c / Km)
  let a : ℝ := Real.exp u
  let b : ℝ := Real.exp v
  have ha_pos : 0 < a := Real.exp_pos u
  have hu_le_zero : u ≤ 0 := min_le_left 0 ((c - 1) / Km)
  have hv_nonneg : 0 ≤ v := le_max_left 0 (c / Km)
  have hab : a ≤ b := Real.exp_le_exp.mpr (hu_le_zero.trans hv_nonneg)
  have ha_le_one : a ≤ 1 := Real.exp_le_one_iff.mpr hu_le_zero
  have hb_ge_zero : 0 ≤ b := (Real.exp_pos v).le
  have hΦa : michaelisMentenImplicit Km a ≤ c := by
    rw [michaelisMentenImplicit_def]
    have hloga : Real.log a = u := Real.log_exp u
    rw [hloga]
    have hu_bound : u ≤ (c - 1) / Km := min_le_right 0 ((c - 1) / Km)
    have hmul : Km * u ≤ c - 1 := by
      have h := mul_le_mul_of_nonneg_left hu_bound hKm.le
      rwa [mul_div_cancel₀ _ hKm.ne'] at h
    linarith
  have hΦb : c ≤ michaelisMentenImplicit Km b := by
    rw [michaelisMentenImplicit_def]
    have hlogb : Real.log b = v := Real.log_exp v
    rw [hlogb]
    have hv_bound : c / Km ≤ v := le_max_right 0 (c / Km)
    have hmul : c ≤ Km * v := by
      have h := mul_le_mul_of_nonneg_left hv_bound hKm.le
      rwa [mul_div_cancel₀ _ hKm.ne'] at h
    linarith
  have hcont : ContinuousOn (michaelisMentenImplicit Km) (Set.Icc a b) := by
    intro x hx
    have hx_ne : x ≠ 0 := (ha_pos.trans_le hx.1).ne'
    have hc_at : ContinuousAt (michaelisMentenImplicit Km) x := by
      unfold michaelisMentenImplicit
      exact continuousAt_id.add (continuousAt_const.mul (Real.continuousAt_log hx_ne))
    exact hc_at.continuousWithinAt
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hab hcont ⟨hΦa, hΦb⟩
  exact ⟨y, ha_pos.trans_le hy_mem.1, hy_eq⟩

/-- For `0 < Km` and every time `t : ℝ`, the implicit equation
`michaelisMentenImplicit Km y = 1 - t` uniquely determines a positive concentration `0 < y`. -/
theorem existsUnique_pos_michaelisMentenImplicit {Km : ℝ} (hKm : 0 < Km) (t : ℝ) :
    ∃! y : ℝ, 0 < y ∧ michaelisMentenImplicit Km y = 1 - t := by
  obtain ⟨y, hy_pos, hy_eq⟩ := surjOn_michaelisMentenImplicit hKm (Set.mem_univ (1 - t))
  refine ⟨y, ⟨hy_pos, hy_eq⟩, fun z ⟨hz_pos, hz_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_michaelisMentenImplicit hKm).injOn hz_pos hy_pos (hz_eq.trans hy_eq.symm)

/-- Global positive implicit solution `y(t) > 0` of `y' = -y / (Km + y)`, `y(0) = 1`. -/
noncomputable def michaelisMentenSol {Km : ℝ} (hKm : 0 < Km) (t : ℝ) : ℝ :=
  Classical.choose (existsUnique_pos_michaelisMentenImplicit hKm t)

/-- Strict positivity `0 < michaelisMentenSol hKm t` for every `t : ℝ`. -/
theorem michaelisMentenSol_pos {Km : ℝ} (hKm : 0 < Km) (t : ℝ) : 0 < michaelisMentenSol hKm t :=
  (existsUnique_pos_michaelisMentenImplicit hKm t).choose_spec.1.1

/-- Global implicit identity `michaelisMentenImplicit Km (michaelisMentenSol hKm t) = 1 - t`. -/
@[simp, grind =]
theorem michaelisMentenImplicit_michaelisMentenSol {Km : ℝ} (hKm : 0 < Km) (t : ℝ) :
    michaelisMentenImplicit Km (michaelisMentenSol hKm t) = 1 - t :=
  (existsUnique_pos_michaelisMentenImplicit hKm t).choose_spec.1.2

/-- Initial condition `michaelisMentenSol hKm 0 = 1`. -/
@[simp, grind =]
theorem michaelisMentenSol_zero {Km : ℝ} (hKm : 0 < Km) : michaelisMentenSol hKm 0 = 1 :=
  (existsUnique_pos_michaelisMentenImplicit hKm 0).unique
    (existsUnique_pos_michaelisMentenImplicit hKm 0).choose_spec.1 ⟨zero_lt_one, by simp⟩

private lemma continuousAt_michaelisMentenSol {Km : ℝ} (hKm : 0 < Km) (t : ℝ) :
    ContinuousAt (michaelisMentenSol hKm) t := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let y₀ := michaelisMentenSol hKm t
  have hy₀ : 0 < y₀ := michaelisMentenSol_pos hKm t
  let y₁ := y₀ - min (y₀ / 2) (ε / 2)
  let y₂ := y₀ + ε / 2
  have hy₁ : 0 < y₁ := by dsimp [y₁]; linarith [min_le_left (y₀ / 2) (ε / 2)]
  have hy₁₀ : y₁ < y₀ := by dsimp [y₁]; linarith [lt_min (half_pos hy₀) (half_pos hε)]
  have hy₀₂ : y₀ < y₂ := by dsimp [y₂]; linarith
  have hmono := strictMonoOn_michaelisMentenImplicit hKm
  have hΦ₁ : michaelisMentenImplicit Km y₁ < 1 - t := by simpa [y₀] using hmono hy₁ hy₀ hy₁₀
  have hΦ₂ : 1 - t < michaelisMentenImplicit Km y₂ := by
    simpa [y₀] using hmono hy₀ (hy₀.trans hy₀₂) hy₀₂
  refine ⟨min ((1 - t) - michaelisMentenImplicit Km y₁)
    (michaelisMentenImplicit Km y₂ - (1 - t)),
    lt_min (sub_pos.mpr hΦ₁) (sub_pos.mpr hΦ₂), fun {t'} ht' ↦ ?_⟩
  rw [Real.dist_eq, abs_lt, neg_lt, lt_min_iff, lt_min_iff] at ht'
  have hy' := michaelisMentenSol_pos hKm t'
  have hlo : y₁ < michaelisMentenSol hKm t' := lt_of_not_ge fun hle ↦ by
    linarith [ht'.2.1, hmono.monotoneOn hy' hy₁ hle,
      michaelisMentenImplicit_michaelisMentenSol hKm t']
  have hhi : michaelisMentenSol hKm t' < y₂ := lt_of_not_ge fun hle ↦ by
    linarith [ht'.1.2, hmono.monotoneOn (hy₀.trans hy₀₂) hy' hle,
      michaelisMentenImplicit_michaelisMentenSol hKm t']
  rw [Real.dist_eq, abs_sub_lt_iff]
  dsimp only [y₀, y₁, y₂] at hlo hhi
  constructor <;> linarith [min_le_right (michaelisMentenSol hKm t / 2) (ε / 2)]

/-- At every `t : ℝ`, `michaelisMentenSol hKm` satisfies `y'(t) = -y(t) / (Km + y(t))`. -/
theorem hasDerivAt_michaelisMentenSol {Km : ℝ} (hKm : 0 < Km) (t : ℝ) :
    HasDerivAt (michaelisMentenSol hKm)
      (michaelisMentenField Km (michaelisMentenSol hKm t)) t := by
  let y₀ := michaelisMentenSol hKm t
  have hy₀ : 0 < y₀ := michaelisMentenSol_pos hKm t
  let g : ℝ → ℝ := fun u ↦ michaelisMentenSol hKm (1 - u)
  have hg_cont : ContinuousAt g (1 - t) :=
    (continuousAt_michaelisMentenSol hKm (1 - (1 - t))).comp
      (continuous_const.sub continuous_id).continuousAt
  have hΦ_deriv : HasDerivAt (michaelisMentenImplicit Km) ((Km + y₀) / y₀) (g (1 - t)) := by
    simpa [g, y₀] using hasDerivAt_michaelisMentenImplicit (Km := Km) hy₀
  have hg_deriv := HasDerivAt.of_local_left_inverse hg_cont hΦ_deriv (by positivity)
    (Filter.Eventually.of_forall fun u ↦ by simp [g])
  have hcomp := hg_deriv.comp t (by simpa using (hasDerivAt_id t).const_sub 1)
  have hfun : (g ∘ fun s : ℝ ↦ 1 - s) = michaelisMentenSol hKm := funext fun s ↦ by simp [g]
  rw [hfun] at hcomp
  convert hcomp using 1
  rw [michaelisMentenField_apply, inv_div]; ring

/-- Uniqueness of positive solutions to the Michaelis–Menten IVP on `[0, T]` (`0 ≤ T`, `0 < Km`). -/
theorem michaelisMentenSol_unique {Km T : ℝ} (hKm : 0 < Km) (hT : 0 ≤ T) {y : ℝ → ℝ}
    (hy0 : y 0 = 1) (hdiff : ∀ t ∈ Set.Icc 0 T, DifferentiableWithinAt ℝ y (Set.Icc 0 T) t)
    (hpos : ∀ t ∈ Set.Icc 0 T, 0 < y t) (hode : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt y (michaelisMentenField Km (y t)) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, y t = michaelisMentenSol hKm t := fun t ht ↦
  (existsUnique_pos_michaelisMentenImplicit hKm t).unique
    ⟨hpos t ht, (michaelisMenten_ivp_iff hKm hT hy0 hdiff hpos).mp hode t ht⟩
    (existsUnique_pos_michaelisMentenImplicit hKm t).choose_spec.1

end ScalarBenchmarks

/-! ### 3. Kronecker-Product Trial Space and Linear Normal Equations -/

section KroneckerNormalEquations

variable {m n : ℕ}

/-- The `1 × m` row matrix `φ(t)ᵀ` evaluating the scalar finite element basis `φ : Fin m → ℝ → ℝ`
at time `t`. -/
def basisRowMatrix (φ : Fin m → ℝ → ℝ) (t : ℝ) : Matrix Unit (Fin m) ℝ :=
  Matrix.of fun _ i ↦ φ i t

/-- Definitional expansion of `basisRowMatrix`. -/
theorem basisRowMatrix_def (φ : Fin m → ℝ → ℝ) (t : ℝ) :
    basisRowMatrix φ t = Matrix.of fun _ i ↦ φ i t := by rfl

@[simp, grind =]
theorem basisRowMatrix_apply (φ : Fin m → ℝ → ℝ) (t : ℝ) (u : Unit) (i : Fin m) :
    basisRowMatrix φ t u i = φ i t := by rfl

/-- The Kronecker product `φ(t)ᵀ ⊗ I_n` indexed on `(Unit × Fin n) × (Fin m × Fin n)`. -/
def kroneckerBasisMatrix (φ : Fin m → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    Matrix (Unit × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.kroneckerMap (· * ·) (basisRowMatrix φ t) (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional expansion of `kroneckerBasisMatrix`. -/
theorem kroneckerBasisMatrix_def (φ : Fin m → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    kroneckerBasisMatrix φ n t =
      Matrix.kroneckerMap (· * ·) (basisRowMatrix φ t) (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

@[simp, grind =]
theorem kroneckerBasisMatrix_apply (φ : Fin m → ℝ → ℝ) (n : ℕ) (t : ℝ)
    (u : Unit × Fin n) (v : Fin m × Fin n) :
    kroneckerBasisMatrix φ n t u v = if u.2 = v.2 then φ v.1 t else 0 := by
  simp [kroneckerBasisMatrix_def, Matrix.one_apply]

/-- Row-reindexed Kronecker basis matrix `φ(t)ᵀ ⊗ I_n : Matrix (Fin n) (Fin m × Fin n) ℝ` via
`(Equiv.punitProd (Fin n)).symm`. -/
def linearTrialMatrix (φ : Fin m → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    Matrix (Fin n) (Fin m × Fin n) ℝ :=
  (kroneckerBasisMatrix φ n t).submatrix (Equiv.punitProd (Fin n)).symm id

/-- Definitional expansion of `linearTrialMatrix`. -/
theorem linearTrialMatrix_def (φ : Fin m → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    linearTrialMatrix φ n t =
      (kroneckerBasisMatrix φ n t).submatrix (Equiv.punitProd (Fin n)).symm id := by rfl

@[simp, grind =]
theorem linearTrialMatrix_apply (φ : Fin m → ℝ → ℝ) (n : ℕ) (t : ℝ)
    (j : Fin n) (i : Fin m) (k : Fin n) :
    linearTrialMatrix φ n t j (i, k) = if j = k then φ i t else 0 := by
  simp [linearTrialMatrix_def]

/-- Finite element trial function `y^h(t, x) = (φ(t)ᵀ ⊗ I_n) x : Fin n → ℝ` for coefficient vector
`x : Fin m × Fin n → ℝ`. -/
def linearTrialFun (φ : Fin m → ℝ → ℝ) (n : ℕ) (x : Fin m × Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  (linearTrialMatrix φ n t).mulVec x

/-- Definitional expansion of `linearTrialFun`. -/
theorem linearTrialFun_def (φ : Fin m → ℝ → ℝ) (n : ℕ) (x : Fin m × Fin n → ℝ) (t : ℝ) :
    linearTrialFun φ n x t = (linearTrialMatrix φ n t).mulVec x := by rfl

@[simp, grind =]
theorem linearTrialFun_apply (φ : Fin m → ℝ → ℝ) (n : ℕ) (x : Fin m × Fin n → ℝ) (t : ℝ)
    (j : Fin n) :
    linearTrialFun φ n x t j = ∑ i : Fin m, φ i t * x (i, j) := by
  rw [linearTrialFun_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Coordinatewise time derivative of `linearTrialFun`: when every `φ i` is differentiable at `t`,
the `j`-th component of `s ↦ linearTrialFun φ n x s` has derivative
`linearTrialFun (fun i s ↦ deriv (φ i) s) n x t j` at `t`. -/
theorem hasDerivAt_linearTrialFun {φ : Fin m → ℝ → ℝ} {t : ℝ}
    (hφ : ∀ i : Fin m, DifferentiableAt ℝ (φ i) t) (n : ℕ) (x : Fin m × Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun s ↦ linearTrialFun φ n x s j)
      (linearTrialFun (fun i s ↦ deriv (φ i) s) n x t j) t := by
  simp only [linearTrialFun_apply]
  exact HasDerivAt.fun_sum fun i _ ↦ (hφ i).hasDerivAt.mul_const (x (i, j))

/-- Pointwise residual matrix `Z(t) = φ'(t)ᵀ ⊗ I_n - A(t) (φ(t)ᵀ ⊗ I_n)` of the linear ODE system
`y'(t) = A(t) y(t) + b(t)`. -/
noncomputable def linearResidualMatrix (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) : Matrix (Fin n) (Fin m × Fin n) ℝ :=
  linearTrialMatrix (fun i s ↦ deriv (φ i) s) n t - A t * linearTrialMatrix φ n t

/-- Definitional expansion of `linearResidualMatrix`. -/
theorem linearResidualMatrix_def (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    linearResidualMatrix φ A t =
      linearTrialMatrix (fun i s ↦ deriv (φ i) s) n t - A t * linearTrialMatrix φ n t := by rfl

@[simp, grind =]
theorem linearResidualMatrix_apply (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (j : Fin n) (i : Fin m) (k : Fin n) :
    linearResidualMatrix φ A t j (i, k) =
      (if j = k then deriv (φ i) t else 0) - A t j k * φ i t := by
  rw [linearResidualMatrix_def, Matrix.sub_apply, linearTrialMatrix_apply, Matrix.mul_apply]
  simp [mul_ite]

/-- Pointwise residual vector `r(t, x) = Z(t) x - b(t)` of the linear ODE system
`y'(t) = A(t) y(t) + b(t)`. -/
noncomputable def linearResidualVec (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (x : Fin m × Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  (linearResidualMatrix φ A t).mulVec x - b t

/-- Definitional expansion of `linearResidualVec`. -/
theorem linearResidualVec_def (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (x : Fin m × Fin n → ℝ) (t : ℝ) :
    linearResidualVec φ A b x t = (linearResidualMatrix φ A t).mulVec x - b t := by rfl

@[simp, grind =]
theorem linearResidualVec_apply (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (x : Fin m × Fin n → ℝ) (t : ℝ) (j : Fin n) :
    linearResidualVec φ A b x t j = ((linearResidualMatrix φ A t).mulVec x) j - b t j := by rfl

/-- Identification of `linearResidualVec φ A b x t` with the trial ODE residual
`(y^h)'(t, x) - A(t) y^h(t, x) - b(t)`. -/
theorem linearResidualVec_eq (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (x : Fin m × Fin n → ℝ) (t : ℝ) :
    linearResidualVec φ A b x t =
      linearTrialFun (fun i s ↦ deriv (φ i) s) n x t -
        (A t).mulVec (linearTrialFun φ n x t) - b t := by
  rw [linearResidualVec_def, linearResidualMatrix_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    linearTrialFun_def, linearTrialFun_def]

/-- Integrated residual Gram matrix `Q = ∫_{t₀}^T Z(t)ᵀ Z(t) dt`. -/
noncomputable def linearGramQ (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t₀ T : ℝ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.of fun u v ↦
    ∫ t in t₀..T, ((linearResidualMatrix φ A t).transpose * linearResidualMatrix φ A t) u v

/-- Definitional expansion of `linearGramQ`. -/
theorem linearGramQ_def (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℝ) :
    linearGramQ φ A t₀ T = Matrix.of fun u v ↦
      ∫ t in t₀..T, ((linearResidualMatrix φ A t).transpose * linearResidualMatrix φ A t) u v := by
  rfl

@[simp, grind =]
theorem linearGramQ_apply (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℝ)
    (u v : Fin m × Fin n) :
    linearGramQ φ A t₀ T u v =
      ∫ t in t₀..T, ((linearResidualMatrix φ A t).transpose * linearResidualMatrix φ A t) u v := by
  rfl

/-- Integrated right-hand side vector `p = ∫_{t₀}^T Z(t)ᵀ b(t) dt`. -/
noncomputable def linearRhsP (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (t₀ T : ℝ) : Fin m × Fin n → ℝ :=
  fun u ↦ ∫ t in t₀..T, ((linearResidualMatrix φ A t).transpose.mulVec (b t)) u

/-- Definitional expansion of `linearRhsP`. -/
theorem linearRhsP_def (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (t₀ T : ℝ) :
    linearRhsP φ A b t₀ T =
      fun u ↦ ∫ t in t₀..T, ((linearResidualMatrix φ A t).transpose.mulVec (b t)) u := by rfl

@[simp, grind =]
theorem linearRhsP_apply (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (t₀ T : ℝ) (u : Fin m × Fin n) :
    linearRhsP φ A b t₀ T u =
      ∫ t in t₀..T, ((linearResidualMatrix φ A t).transpose.mulVec (b t)) u := by rfl

/-- Initial-time trace matrix `R = φ(t₀)ᵀ ⊗ I_n`. -/
def linearInitR (φ : Fin m → ℝ → ℝ) (n : ℕ) (t₀ : ℝ) :
    Matrix (Fin n) (Fin m × Fin n) ℝ :=
  linearTrialMatrix φ n t₀

/-- Definitional expansion of `linearInitR`. -/
theorem linearInitR_def (φ : Fin m → ℝ → ℝ) (n : ℕ) (t₀ : ℝ) :
    linearInitR φ n t₀ = linearTrialMatrix φ n t₀ := by rfl

@[simp, grind =]
theorem linearInitR_apply (φ : Fin m → ℝ → ℝ) (n : ℕ) (t₀ : ℝ)
    (j : Fin n) (i : Fin m) (k : Fin n) :
    linearInitR φ n t₀ j (i, k) = if j = k then φ i t₀ else 0 := by
  rw [linearInitR_def, linearTrialMatrix_apply]

/-- Combined normal-equations matrix `Q + Rᵀ R`. -/
noncomputable def linearNormalMatrix (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t₀ T : ℝ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  linearGramQ φ A t₀ T + (linearInitR φ n t₀).transpose * linearInitR φ n t₀

/-- Definitional expansion of `linearNormalMatrix`. -/
theorem linearNormalMatrix_def (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t₀ T : ℝ) :
    linearNormalMatrix φ A t₀ T =
      linearGramQ φ A t₀ T + (linearInitR φ n t₀).transpose * linearInitR φ n t₀ := by rfl

@[simp, grind =]
theorem linearNormalMatrix_apply (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t₀ T : ℝ) (u v : Fin m × Fin n) :
    linearNormalMatrix φ A t₀ T u v =
      linearGramQ φ A t₀ T u v + ((linearInitR φ n t₀).transpose * linearInitR φ n t₀) u v := by rfl

/-- Combined normal-equations right-hand side vector `p + Rᵀ g`. -/
noncomputable def linearNormalRhs (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (g : Fin n → ℝ) (t₀ T : ℝ) : Fin m × Fin n → ℝ :=
  linearRhsP φ A b t₀ T + (linearInitR φ n t₀).transpose.mulVec g

/-- Definitional expansion of `linearNormalRhs`. -/
theorem linearNormalRhs_def (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (g : Fin n → ℝ) (t₀ T : ℝ) :
    linearNormalRhs φ A b g t₀ T =
      linearRhsP φ A b t₀ T + (linearInitR φ n t₀).transpose.mulVec g := by rfl

@[simp, grind =]
theorem linearNormalRhs_apply (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (g : Fin n → ℝ) (t₀ T : ℝ) (u : Fin m × Fin n) :
    linearNormalRhs φ A b g t₀ T u =
      linearRhsP φ A b t₀ T u + ((linearInitR φ n t₀).transpose.mulVec g) u := by rfl

/-- Continuous least-squares objective
`(1 / 2) ∫_{t₀}^T r(t, x)ᵀ r(t, x) dt + (1 / 2) ‖y^h(t₀, x) - g‖_2^2`
for the `n`-dimensional linear initial-value problem `y'(t) = A(t) y(t) + b(t)`, `y(t₀) = g`. -/
noncomputable def linearLsfemObjective (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (g : Fin n → ℝ) (t₀ T : ℝ) (x : Fin m × Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ t in t₀..T, dotProduct (linearResidualVec φ A b x t)
    (linearResidualVec φ A b x t)) +
    (1 / 2 : ℝ) * dotProduct (linearTrialFun φ n x t₀ - g) (linearTrialFun φ n x t₀ - g)

/-- Definitional expansion of `linearLsfemObjective`. -/
theorem linearLsfemObjective_def (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) (g : Fin n → ℝ) (t₀ T : ℝ) (x : Fin m × Fin n → ℝ) :
    linearLsfemObjective φ A b g t₀ T x =
      (1 / 2 : ℝ) * (∫ t in t₀..T, dotProduct (linearResidualVec φ A b x t)
        (linearResidualVec φ A b x t)) +
        (1 / 2 : ℝ) * dotProduct (linearTrialFun φ n x t₀ - g) (linearTrialFun φ n x t₀ - g) := by
  rfl

/-! #### Continuity, Integrability, and Bilinear Integral Identities -/

private lemma continuousOn_linearResidualMatrix_entry {φ : Fin m → ℝ → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ}
    (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hA : ContinuousOn A s)
    (j : Fin n) (u : Fin m × Fin n) :
    ContinuousOn (fun t ↦ linearResidualMatrix φ A t j u) s := by
  rcases u with ⟨i, k⟩
  have hd : ContinuousOn (deriv (φ i)) s := ((hφ i).continuous_deriv le_rfl).continuousOn
  have hφ_c : ContinuousOn (φ i) s := (hφ i).continuous.continuousOn
  have hA_jk : ContinuousOn (fun t ↦ A t j k) s :=
    (continuous_apply k).comp_continuousOn ((continuous_apply j).comp_continuousOn hA)
  have h1 : ContinuousOn (fun t ↦ if j = k then deriv (φ i) t else 0) s := by
    by_cases hjk : j = k <;> simp [hjk, hd, continuousOn_const]
  exact (h1.sub (hA_jk.mul hφ_c)).congr fun t _ ↦ linearResidualMatrix_apply φ A t j i k

private lemma continuousOn_linearResidualMatrix_mulVec_entry {φ : Fin m → ℝ → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ}
    (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hA : ContinuousOn A s)
    (x : Fin m × Fin n → ℝ) (j : Fin n) :
    ContinuousOn (fun t ↦ ((linearResidualMatrix φ A t).mulVec x) j) s := by
  simp only [Matrix.mulVec, dotProduct]
  exact continuousOn_finsetSum Finset.univ fun u _ ↦
    (continuousOn_linearResidualMatrix_entry hφ hA j u).mul continuousOn_const

private lemma dotProduct_linearGramQ_mulVec {φ : Fin m → ℝ → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (ht : t₀ ≤ T) (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hA : ContinuousOn A (Set.Icc t₀ T))
    (x y : Fin m × Fin n → ℝ) :
    dotProduct x ((linearGramQ φ A t₀ T).mulVec y) =
      ∫ t in t₀..T, dotProduct ((linearResidualMatrix φ A t).mulVec x)
        ((linearResidualMatrix φ A t).mulVec y) := by
  have hZZ_cont (u v : Fin m × Fin n) : ContinuousOn
      (fun t ↦ ((linearResidualMatrix φ A t).transpose * linearResidualMatrix φ A t) u v)
      (Set.Icc t₀ T) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuousOn_linearResidualMatrix_entry hφ hA j u).mul
        (continuousOn_linearResidualMatrix_entry hφ hA j v)
  have hint_term (u v : Fin m × Fin n) : IntervalIntegrable
      (fun t ↦ (x u * y v) *
        ((linearResidualMatrix φ A t).transpose * linearResidualMatrix φ A t) u v)
      volume t₀ T :=
    (continuousOn_const.mul (hZZ_cont u v)).intervalIntegrable_of_Icc ht
  have hint_row (u : Fin m × Fin n) : IntervalIntegrable
      (fun t ↦ ∑ v : Fin m × Fin n, (x u * y v) *
        ((linearResidualMatrix φ A t).transpose * linearResidualMatrix φ A t) u v)
      volume t₀ T :=
    (continuousOn_finsetSum Finset.univ fun v _ ↦
      continuousOn_const.mul (hZZ_cont u v)).intervalIntegrable_of_Icc ht
  have hpt : (fun t ↦ dotProduct ((linearResidualMatrix φ A t).mulVec x)
      ((linearResidualMatrix φ A t).mulVec y)) =
      fun t ↦ ∑ u : Fin m × Fin n, ∑ v : Fin m × Fin n, (x u * y v) *
        ((linearResidualMatrix φ A t).transpose * linearResidualMatrix φ A t) u v := by
    ext t
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
    calc
      ∑ j : Fin n, (∑ u, linearResidualMatrix φ A t j u * x u) *
          (∑ v, linearResidualMatrix φ A t j v * y v)
        = ∑ j : Fin n, ∑ u : Fin m × Fin n, ∑ v : Fin m × Fin n,
            (x u * y v) * (linearResidualMatrix φ A t j u * linearResidualMatrix φ A t j v) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by ring
      _ = ∑ u : Fin m × Fin n, ∑ j : Fin n, ∑ v : Fin m × Fin n,
            (x u * y v) * (linearResidualMatrix φ A t j u * linearResidualMatrix φ A t j v) :=
          Finset.sum_comm
      _ = ∑ u : Fin m × Fin n, ∑ v : Fin m × Fin n, (x u * y v) *
            ∑ j : Fin n, linearResidualMatrix φ A t j u * linearResidualMatrix φ A t j v := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum]
  rw [hpt, intervalIntegral.integral_finsetSum fun u _ ↦ hint_row u]
  simp only [dotProduct, Matrix.mulVec, linearGramQ_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun v _ ↦ hint_term u v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  ring

private lemma dotProduct_linearRhsP {φ : Fin m → ℝ → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {b : ℝ → Fin n → ℝ} {t₀ T : ℝ}
    (ht : t₀ ≤ T) (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hA : ContinuousOn A (Set.Icc t₀ T))
    (hb : ContinuousOn b (Set.Icc t₀ T)) (x : Fin m × Fin n → ℝ) :
    dotProduct x (linearRhsP φ A b t₀ T) =
      ∫ t in t₀..T, dotProduct ((linearResidualMatrix φ A t).mulVec x) (b t) := by
  have hZb_cont (u : Fin m × Fin n) : ContinuousOn
      (fun t ↦ ((linearResidualMatrix φ A t).transpose.mulVec (b t)) u) (Set.Icc t₀ T) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuousOn_linearResidualMatrix_entry hφ hA j u).mul
        ((continuous_apply j).comp_continuousOn hb)
  have hint (u : Fin m × Fin n) : IntervalIntegrable
      (fun t ↦ x u * ((linearResidualMatrix φ A t).transpose.mulVec (b t)) u) volume t₀ T :=
    (continuousOn_const.mul (hZb_cont u)).intervalIntegrable_of_Icc ht
  have hpt : (fun t ↦ dotProduct ((linearResidualMatrix φ A t).mulVec x) (b t)) =
      fun t ↦ ∑ u : Fin m × Fin n,
        x u * ((linearResidualMatrix φ A t).transpose.mulVec (b t)) u := by
    ext t
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
    calc
      ∑ j : Fin n, (∑ u, linearResidualMatrix φ A t j u * x u) * b t j
        = ∑ j : Fin n, ∑ u : Fin m × Fin n, x u * (linearResidualMatrix φ A t j u * b t j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun u _ ↦ by ring
      _ = ∑ u : Fin m × Fin n, ∑ j : Fin n, x u * (linearResidualMatrix φ A t j u * b t j) :=
          Finset.sum_comm
      _ = ∑ u : Fin m × Fin n, x u * ∑ j : Fin n, linearResidualMatrix φ A t j u * b t j := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
  rw [hpt, intervalIntegral.integral_finsetSum fun u _ ↦ hint u]
  simp only [dotProduct, linearRhsP_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]

private lemma dotProduct_transpose_mulVec {k l : Type*} [Fintype k] [Fintype l]
    (M : Matrix k l ℝ) (x : l → ℝ) (g : k → ℝ) :
    dotProduct x (M.transpose.mulVec g) = dotProduct (M.mulVec x) g := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  calc
    ∑ u : l, x u * ∑ j : k, M j u * g j
      = ∑ u : l, ∑ j : k, (M j u * x u) * g j := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : k, ∑ u : l, (M j u * x u) * g j := Finset.sum_comm
    _ = ∑ j : k, (∑ u : l, M j u * x u) * g j := by
        refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm

private lemma dotProduct_transpose_mul_mulVec {k l : Type*} [Fintype k] [Fintype l]
    (M : Matrix k l ℝ) (x y : l → ℝ) :
    dotProduct x ((M.transpose * M).mulVec y) = dotProduct (M.mulVec x) (M.mulVec y) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec]

/-- Quadratic form representation of `(linearNormalMatrix φ A t₀ T).mulVec x` as the sum of the
integrated squared residual and initial-time squared value. -/
theorem dotProduct_linearNormalMatrix_mulVec_self {φ : Fin m → ℝ → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (ht : t₀ ≤ T) (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hA : ContinuousOn A (Set.Icc t₀ T))
    (x : Fin m × Fin n → ℝ) :
    dotProduct x ((linearNormalMatrix φ A t₀ T).mulVec x) =
      (∫ t in t₀..T, dotProduct ((linearResidualMatrix φ A t).mulVec x)
        ((linearResidualMatrix φ A t).mulVec x)) +
        dotProduct (linearTrialFun φ n x t₀) (linearTrialFun φ n x t₀) := by
  rw [linearNormalMatrix_def, Matrix.add_mulVec, dotProduct_add,
    dotProduct_linearGramQ_mulVec ht hφ hA x x,
    dotProduct_transpose_mul_mulVec (linearInitR φ n t₀) x x,
    linearInitR_def, ← linearTrialFun_def]

/-! #### 1. Quadratic Expansion of the Continuous Least-Squares Objective -/

/-- Exact quadratic expansion of `linearLsfemObjective` in terms of `linearNormalMatrix`
(`Q + Rᵀ R`) and `linearNormalRhs` (`p + Rᵀ g`). -/
theorem linearLsfemObjective_eq_quadratic {φ : Fin m → ℝ → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {b : ℝ → Fin n → ℝ} (g : Fin n → ℝ) {t₀ T : ℝ}
    (ht : t₀ ≤ T) (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hA : ContinuousOn A (Set.Icc t₀ T))
    (hb : ContinuousOn b (Set.Icc t₀ T)) (x : Fin m × Fin n → ℝ) :
    linearLsfemObjective φ A b g t₀ T x =
      (1 / 2 : ℝ) * dotProduct x ((linearNormalMatrix φ A t₀ T).mulVec x) -
        dotProduct x (linearNormalRhs φ A b g t₀ T) +
        (1 / 2 : ℝ) * ((∫ t in t₀..T, dotProduct (b t) (b t)) + dotProduct g g) := by
  have hZx_cont : ContinuousOn
      (fun t ↦ dotProduct ((linearResidualMatrix φ A t).mulVec x)
        ((linearResidualMatrix φ A t).mulVec x)) (Set.Icc t₀ T) := by
    simp only [dotProduct]
    exact continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuousOn_linearResidualMatrix_mulVec_entry hφ hA x j).mul
        (continuousOn_linearResidualMatrix_mulVec_entry hφ hA x j)
  have hZb_cont : ContinuousOn
      (fun t ↦ dotProduct ((linearResidualMatrix φ A t).mulVec x) (b t)) (Set.Icc t₀ T) := by
    simp only [dotProduct]
    exact continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuousOn_linearResidualMatrix_mulVec_entry hφ hA x j).mul
        ((continuous_apply j).comp_continuousOn hb)
  have hbb_cont : ContinuousOn (fun t ↦ dotProduct (b t) (b t)) (Set.Icc t₀ T) := by
    simp only [dotProduct]
    exact continuousOn_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp_continuousOn hb).mul
        ((continuous_apply j).comp_continuousOn hb)
  have hint_Zx := hZx_cont.intervalIntegrable_of_Icc (μ := volume) ht
  have hint_Zb := hZb_cont.intervalIntegrable_of_Icc (μ := volume) ht
  have hint_bb := hbb_cont.intervalIntegrable_of_Icc (μ := volume) ht
  have hres_pt : (fun t ↦ dotProduct (linearResidualVec φ A b x t) (linearResidualVec φ A b x t)) =
      fun t ↦ (dotProduct ((linearResidualMatrix φ A t).mulVec x)
        ((linearResidualMatrix φ A t).mulVec x) -
          2 * dotProduct ((linearResidualMatrix φ A t).mulVec x) (b t)) +
        dotProduct (b t) (b t) := by
    ext t
    simp only [linearResidualVec_def, dotProduct, Pi.sub_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hinit_pt : dotProduct (linearTrialFun φ n x t₀ - g) (linearTrialFun φ n x t₀ - g) =
      dotProduct (linearTrialFun φ n x t₀) (linearTrialFun φ n x t₀) -
        2 * dotProduct x ((linearInitR φ n t₀).transpose.mulVec g) + dotProduct g g := by
    rw [dotProduct_transpose_mulVec, linearInitR_def, ← linearTrialFun_def]
    simp only [dotProduct, Pi.sub_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [linearLsfemObjective_def, hres_pt,
    intervalIntegral.integral_add (hint_Zx.sub (hint_Zb.const_mul 2)) hint_bb,
    intervalIntegral.integral_sub hint_Zx (hint_Zb.const_mul 2),
    intervalIntegral.integral_const_mul, hinit_pt,
    dotProduct_linearNormalMatrix_mulVec_self ht hφ hA x,
    linearNormalRhs_def, dotProduct_add, dotProduct_linearRhsP ht hφ hA hb x]
  ring

/-! #### 2. Symmetry and Positive Semidefiniteness of the Normal Matrix -/

/-- Symmetry `(Q + Rᵀ R)ᵀ = Q + Rᵀ R` of `linearNormalMatrix`. -/
theorem isSymm_linearNormalMatrix (φ : Fin m → ℝ → ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t₀ T : ℝ) :
    (linearNormalMatrix φ A t₀ T).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, linearNormalMatrix_apply, linearGramQ_apply,
    Matrix.mul_apply]
  congr 1
  · refine congrArg (fun f : ℝ → ℝ ↦ ∫ t in t₀..T, f t) (funext fun t ↦ ?_)
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Positive semidefiniteness of `linearNormalMatrix` on `[t₀, T]` (`t₀ ≤ T`). -/
theorem posSemidef_linearNormalMatrix {φ : Fin m → ℝ → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (ht : t₀ ≤ T) (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hA : ContinuousOn A (Set.Icc t₀ T)) :
    (linearNormalMatrix φ A t₀ T).PosSemidef := by
  have hHerm : (linearNormalMatrix φ A t₀ T).IsHermitian := by
    ext u v
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun (isSymm_linearNormalMatrix φ A t₀ T) u) v
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  rw [star_trivial, dotProduct_linearNormalMatrix_mulVec_self ht hφ hA x]
  refine add_nonneg ?_ ?_
  · refine intervalIntegral.integral_nonneg ht fun t _ ↦ ?_
    exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  · exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _

/-! #### 3. Normal Equations Characterization of Global Minimizers -/

private lemma dotProduct_symm_mulVec {k : Type*} [Fintype k] {M : Matrix k k ℝ}
    (hM : M.IsSymm) (x y : k → ℝ) :
    dotProduct x (M.mulVec y) = dotProduct y (M.mulVec x) := by
  simp only [dotProduct, Matrix.mulVec]
  calc
    ∑ u : k, x u * ∑ v : k, M u v * y v
      = ∑ u : k, ∑ v : k, y v * (M v u * x u) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hvu : M u v = M v u := by
          have := congrFun (congrFun hM v) u
          simpa [Matrix.transpose_apply] using this
        rw [hvu]
        ring
    _ = ∑ v : k, ∑ u : k, y v * (M v u * x u) := Finset.sum_comm
    _ = ∑ v : k, y v * ∑ u : k, M v u * x u :=
        Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm

private lemma linearLsfemObjective_add_sub {φ : Fin m → ℝ → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {b : ℝ → Fin n → ℝ} (g : Fin n → ℝ) {t₀ T : ℝ}
    (ht : t₀ ≤ T) (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hA : ContinuousOn A (Set.Icc t₀ T))
    (hb : ContinuousOn b (Set.Icc t₀ T)) (x d : Fin m × Fin n → ℝ) :
    linearLsfemObjective φ A b g t₀ T (x + d) - linearLsfemObjective φ A b g t₀ T x =
      dotProduct d ((linearNormalMatrix φ A t₀ T).mulVec x - linearNormalRhs φ A b g t₀ T) +
        (1 / 2 : ℝ) * dotProduct d ((linearNormalMatrix φ A t₀ T).mulVec d) := by
  let M := linearNormalMatrix φ A t₀ T
  let q := linearNormalRhs φ A b g t₀ T
  have hsymm := dotProduct_symm_mulVec (isSymm_linearNormalMatrix φ A t₀ T) x d
  rw [linearLsfemObjective_eq_quadratic g ht hφ hA hb (x + d),
    linearLsfemObjective_eq_quadratic g ht hφ hA hb x]
  change (1 / 2 : ℝ) * dotProduct (x + d) (M.mulVec (x + d)) - dotProduct (x + d) q +
      (1 / 2 : ℝ) * ((∫ t in t₀..T, dotProduct (b t) (b t)) + dotProduct g g) -
      ((1 / 2 : ℝ) * dotProduct x (M.mulVec x) - dotProduct x q +
        (1 / 2 : ℝ) * ((∫ t in t₀..T, dotProduct (b t) (b t)) + dotProduct g g)) =
    dotProduct d (M.mulVec x - q) + (1 / 2 : ℝ) * dotProduct d (M.mulVec d)
  rw [Matrix.mulVec_add, add_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_sub, hsymm]
  ring

/-- Global optimality characterization via the normal equations: `xStar` globally minimizes
`linearLsfemObjective` if and only if `(Q + Rᵀ R) xStar = p + Rᵀ g`. -/
theorem forall_linearLsfemObjective_le_iff_normalEq {φ : Fin m → ℝ → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {b : ℝ → Fin n → ℝ} (g : Fin n → ℝ) {t₀ T : ℝ}
    (ht : t₀ ≤ T) (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hA : ContinuousOn A (Set.Icc t₀ T))
    (hb : ContinuousOn b (Set.Icc t₀ T)) (xStar : Fin m × Fin n → ℝ) :
    (∀ x, linearLsfemObjective φ A b g t₀ T xStar ≤ linearLsfemObjective φ A b g t₀ T x) ↔
      (linearNormalMatrix φ A t₀ T).mulVec xStar = linearNormalRhs φ A b g t₀ T := by
  let M := linearNormalMatrix φ A t₀ T
  let q := linearNormalRhs φ A b g t₀ T
  have hpsd := posSemidef_linearNormalMatrix ht hφ hA
  constructor
  · intro hmin
    let r : Fin m × Fin n → ℝ := M.mulVec xStar - q
    let α : ℝ := dotProduct r r
    let β : ℝ := dotProduct r (M.mulVec r)
    have hβ_nonneg : 0 ≤ β := by
      simpa [β] using hpsd.dotProduct_mulVec_nonneg r
    have hden_pos : 0 < 1 + β := by linarith
    let s : ℝ := -α / (1 + β)
    have hstep := linearLsfemObjective_add_sub g ht hφ hA hb xStar (s • r)
    have hdiff_nonneg : 0 ≤ linearLsfemObjective φ A b g t₀ T (xStar + s • r) -
        linearLsfemObjective φ A b g t₀ T xStar := sub_nonneg.mpr (hmin (xStar + s • r))
    rw [hstep, smul_dotProduct, smul_eq_mul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at hdiff_nonneg
    change 0 ≤ s * α + (1 / 2 : ℝ) * (s * (s * β)) at hdiff_nonneg
    have hscaled : 0 ≤ (1 + β) ^ 2 * (s * α + (1 / 2 : ℝ) * (s * (s * β))) :=
      mul_nonneg (sq_nonneg _) hdiff_nonneg
    have hsimp : (1 + β) ^ 2 * (s * α + (1 / 2 : ℝ) * (s * (s * β))) =
        -α ^ 2 * (1 + (1 / 2 : ℝ) * β) := by
      dsimp [s]
      have hne : 1 + β ≠ 0 := hden_pos.ne'
      field_simp
      ring
    rw [hsimp] at hscaled
    have hα_sq_le : α ^ 2 ≤ 0 := by nlinarith
    have hα_zero : α = 0 := sq_eq_zero_iff.mp (le_antisymm hα_sq_le (sq_nonneg α))
    have hr_zero : ∀ u : Fin m × Fin n, r u = 0 := by
      intro u
      have hsum : ∑ v : Fin m × Fin n, r v * r v = 0 := hα_zero
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ ↦ mul_self_nonneg (r v))).mp hsum
        u (Finset.mem_univ u)
      exact mul_self_eq_zero.mp hterm
    ext u
    have hu : M.mulVec xStar u - q u = 0 := hr_zero u
    linarith
  · intro hnorm x
    have hstep := linearLsfemObjective_add_sub g ht hφ hA hb xStar (x - xStar)
    rw [add_sub_cancel, hnorm, sub_self, dotProduct_zero, zero_add] at hstep
    have hnonneg : 0 ≤ dotProduct (x - xStar) (M.mulVec (x - xStar)) := by
      simpa [M] using hpsd.dotProduct_mulVec_nonneg (x - xStar)
    linarith

/-! #### 4. Closed-Form Unique Global Minimizer When `Q + Rᵀ R` Is Invertible -/

/-- Under `IsUnit (linearNormalMatrix φ A t₀ T).det`, `xStar` globally minimizes
`linearLsfemObjective` if and only if
`xStar = (linearNormalMatrix φ A t₀ T)⁻¹.mulVec (linearNormalRhs φ A b g t₀ T)`. -/
theorem forall_linearLsfemObjective_le_iff_eq_inv_mulVec {φ : Fin m → ℝ → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {b : ℝ → Fin n → ℝ} (g : Fin n → ℝ) {t₀ T : ℝ}
    (ht : t₀ ≤ T) (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hA : ContinuousOn A (Set.Icc t₀ T))
    (hb : ContinuousOn b (Set.Icc t₀ T)) (hInv : IsUnit (linearNormalMatrix φ A t₀ T).det)
    (xStar : Fin m × Fin n → ℝ) :
    (∀ x, linearLsfemObjective φ A b g t₀ T xStar ≤ linearLsfemObjective φ A b g t₀ T x) ↔
      xStar = (linearNormalMatrix φ A t₀ T)⁻¹.mulVec (linearNormalRhs φ A b g t₀ T) := by
  rw [forall_linearLsfemObjective_le_iff_normalEq g ht hφ hA hb xStar]
  let M := linearNormalMatrix φ A t₀ T
  let q := linearNormalRhs φ A b g t₀ T
  constructor
  · intro hM
    calc
      xStar = (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ).mulVec xStar :=
        (Matrix.one_mulVec xStar).symm
      _ = (M⁻¹ * M).mulVec xStar := by rw [Matrix.nonsing_inv_mul M hInv]
      _ = M⁻¹.mulVec (M.mulVec xStar) := (Matrix.mulVec_mulVec xStar M⁻¹ M).symm
      _ = M⁻¹.mulVec q := by rw [hM]
  · intro hx
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hInv, Matrix.one_mulVec]

/-- When `Q + Rᵀ R` has unit determinant, `linearLsfemObjective` admits a unique global
minimizer, given explicitly by `(Q + Rᵀ R)⁻¹ (p + Rᵀ g)`. -/
theorem existsUnique_min_linearLsfemObjective {φ : Fin m → ℝ → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {b : ℝ → Fin n → ℝ} (g : Fin n → ℝ) {t₀ T : ℝ}
    (ht : t₀ ≤ T) (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hA : ContinuousOn A (Set.Icc t₀ T))
    (hb : ContinuousOn b (Set.Icc t₀ T)) (hInv : IsUnit (linearNormalMatrix φ A t₀ T).det) :
    ∃! xStar : Fin m × Fin n → ℝ,
      ∀ x, linearLsfemObjective φ A b g t₀ T xStar ≤ linearLsfemObjective φ A b g t₀ T x := by
  let xStar := (linearNormalMatrix φ A t₀ T)⁻¹.mulVec (linearNormalRhs φ A b g t₀ T)
  refine ⟨xStar, (forall_linearLsfemObjective_le_iff_eq_inv_mulVec g ht hφ hA hb hInv xStar).mpr
    rfl, fun y hy ↦ (forall_linearLsfemObjective_le_iff_eq_inv_mulVec g ht hφ hA hb hInv y).mp hy⟩

/-- Closed-form optimal finite element approximation
`y_*^h(t) = (φ(t)ᵀ ⊗ I_n) (Q + Rᵀ R)⁻¹ (p + Rᵀ g)` for any global minimizer `xStar` when
`Q + Rᵀ R` has unit determinant. -/
theorem linearTrialFun_eq_of_forall_linearLsfemObjective_le {φ : Fin m → ℝ → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {b : ℝ → Fin n → ℝ} (g : Fin n → ℝ) {t₀ T : ℝ}
    (ht : t₀ ≤ T) (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hA : ContinuousOn A (Set.Icc t₀ T))
    (hb : ContinuousOn b (Set.Icc t₀ T)) (hInv : IsUnit (linearNormalMatrix φ A t₀ T).det)
    {xStar : Fin m × Fin n → ℝ}
    (hxStar : ∀ x, linearLsfemObjective φ A b g t₀ T xStar ≤ linearLsfemObjective φ A b g t₀ T x)
    (t : ℝ) :
    linearTrialFun φ n xStar t = (linearTrialMatrix φ n t).mulVec
      ((linearNormalMatrix φ A t₀ T)⁻¹.mulVec (linearNormalRhs φ A b g t₀ T)) := by
  rw [(forall_linearLsfemObjective_le_iff_eq_inv_mulVec g ht hφ hA hb hInv xStar).mp hxStar,
    linearTrialFun_def]

/-! #### 5. Strict Positive Definiteness and Invertibility from Basis Linear Independence -/

private lemma eq_zero_of_homogeneous_linear_system_Icc {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {v v' : ℝ → Fin n → ℝ} {t₀ T : ℝ}
    (hA : ContinuousOn A (Set.Icc t₀ T)) (hv0 : v t₀ = 0)
    (hv_deriv : ∀ t ∈ Set.Icc t₀ T, ∀ j : Fin n,
      HasDerivWithinAt (fun s ↦ v s j) (v' t j) (Set.Icc t₀ T) t)
    (hv_eq : ∀ t ∈ Set.Icc t₀ T, v' t = (A t).mulVec (v t)) :
    ∀ t ∈ Set.Icc t₀ T, v t = 0 := by
  let μ : ℝ → ℝ := fun t ↦ ∑ j : Fin n, ∑ k : Fin n, |A t j k|
  have hμ_cont : ContinuousOn μ (Set.Icc t₀ T) :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      continuousOn_finsetSum Finset.univ fun k _ ↦
        continuous_abs.comp_continuousOn
          ((continuous_apply k).comp_continuousOn ((continuous_apply j).comp_continuousOn hA))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hμ_cont
  let K : ℝ := |C| + 1
  let N : ℝ → ℝ := fun t ↦ ∑ j : Fin n, (v t j) ^ 2
  let E : ℝ → ℝ := fun t ↦ Real.exp (-2 * K * t) * N t
  let E' : ℝ → ℝ := fun t ↦
    Real.exp (-2 * K * t) * (2 * dotProduct (v t) ((A t).mulVec (v t)) - 2 * K * N t)
  have hN_deriv : ∀ t ∈ Set.Icc t₀ T,
      HasDerivWithinAt N (2 * dotProduct (v t) ((A t).mulVec (v t))) (Set.Icc t₀ T) t := by
    intro t ht_mem
    have hsum : HasDerivWithinAt N (∑ j : Fin n, 2 * v t j * v' t j) (Set.Icc t₀ T) t :=
      HasDerivWithinAt.fun_sum fun j _ ↦ by
        convert (hv_deriv t ht_mem j).fun_pow 2 using 1
        ring
    convert hsum using 1
    rw [hv_eq t ht_mem, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hE_deriv : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt E (E' t) (Set.Icc t₀ T) t := by
    intro t ht_mem
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (-2 * K * τ))
        ((-2 * K) * Real.exp (-2 * K * t)) (Set.Icc t₀ T) t :=
      (hasDerivAt_exp_const_mul (-2 * K) t).hasDerivWithinAt
    convert hexp.fun_mul (hN_deriv t ht_mem) using 1
    dsimp [E']
    ring
  have hquad_bound : ∀ t ∈ Set.Icc t₀ T, dotProduct (v t) ((A t).mulVec (v t)) ≤ K * N t := by
    intro t ht_mem
    have hμ_le : μ t ≤ C := by
      have hnorm := hC t ht_mem
      rw [Real.norm_eq_abs] at hnorm
      exact (le_abs_self (μ t)).trans hnorm
    have hμ_le_K : μ t ≤ K := by
      dsimp [K]
      linarith [le_abs_self C]
    have hN_nonneg : 0 ≤ N t := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have h1 : dotProduct (v t) ((A t).mulVec (v t)) ≤ μ t * N t := by
      simp only [dotProduct, Matrix.mulVec, μ]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hj_le : (v t j) ^ 2 ≤ N t :=
        Finset.single_le_sum (fun l _ ↦ sq_nonneg (v t l)) (Finset.mem_univ j)
      have hk_le : (v t k) ^ 2 ≤ N t :=
        Finset.single_le_sum (fun l _ ↦ sq_nonneg (v t l)) (Finset.mem_univ k)
      have hprod : |v t j * v t k| ≤ N t := by
        rw [abs_mul]
        have hsq : 0 ≤ (|v t j| - |v t k|) ^ 2 := sq_nonneg _
        have habs_j : |v t j| ^ 2 = (v t j) ^ 2 := sq_abs _
        have habs_k : |v t k| ^ 2 = (v t k) ^ 2 := sq_abs _
        nlinarith
      calc
        v t j * (A t j k * v t k) = A t j k * (v t j * v t k) := by ring
        _ ≤ |A t j k * (v t j * v t k)| := le_abs_self _
        _ = |A t j k| * |v t j * v t k| := abs_mul _ _
        _ ≤ |A t j k| * N t := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_right hμ_le_K hN_nonneg)
  have hE_nonpos : ∀ t ∈ Set.Icc t₀ T, E' t ≤ 0 := by
    intro t ht_mem
    have h := hquad_bound t ht_mem
    have hexp_pos : 0 < Real.exp (-2 * K * t) := Real.exp_pos _
    dsimp [E']
    exact mul_nonpos_of_nonneg_of_nonpos hexp_pos.le (by linarith)
  intro t ht_mem
  have hle : E t ≤ E t₀ := le_of_hasDerivWithinAt_nonpos_Icc hE_deriv hE_nonpos ht_mem
  have hE0 : E t₀ = 0 := by simp [E, N, hv0]
  have hEnonneg : 0 ≤ E t := mul_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hEeq : E t = 0 := le_antisymm (hle.trans_eq hE0) hEnonneg
  have hNeq : N t = 0 := by
    rcases mul_eq_zero.mp hEeq with hexp0 | hN0
    · exact absurd hexp0 (Real.exp_pos _).ne'
    · exact hN0
  ext j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ sq_nonneg (v t l))).mp hNeq
    j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hj

/-- When `t₀ < T` and the scalar basis `φ` is linearly independent on `[t₀, T]`, the
normal-equations matrix `linearNormalMatrix φ A t₀ T` (`Q + Rᵀ R`) is strictly positive
definite. -/
theorem posDef_linearNormalMatrix {φ : Fin m → ℝ → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (ht : t₀ < T) (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hA : ContinuousOn A (Set.Icc t₀ T))
    (hli : ∀ c : Fin m → ℝ, (∀ t ∈ Set.Icc t₀ T, ∑ i, c i * φ i t = 0) → c = 0) :
    (linearNormalMatrix φ A t₀ T).PosDef := by
  have hpsd := posSemidef_linearNormalMatrix ht.le hφ hA
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun x hx_ne ↦ ?_⟩
  rw [star_trivial]
  have hnonneg : 0 ≤ dotProduct x ((linearNormalMatrix φ A t₀ T).mulVec x) :=
    hpsd.dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hx_ne ?_
  have hquad := (dotProduct_linearNormalMatrix_mulVec_self ht.le hφ hA x).symm.trans hzero.symm
  have hint_nonneg : 0 ≤ ∫ t in t₀..T, dotProduct ((linearResidualMatrix φ A t).mulVec x)
      ((linearResidualMatrix φ A t).mulVec x) :=
    intervalIntegral.integral_nonneg ht.le fun t _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have hinit_nonneg : 0 ≤ dotProduct (linearTrialFun φ n x t₀) (linearTrialFun φ n x t₀) :=
    Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have hint_zero : ∫ t in t₀..T, dotProduct ((linearResidualMatrix φ A t).mulVec x)
      ((linearResidualMatrix φ A t).mulVec x) = 0 := by linarith
  have hinit_zero : dotProduct (linearTrialFun φ n x t₀) (linearTrialFun φ n x t₀) = 0 := by
    linarith
  have hv0 : linearTrialFun φ n x t₀ = 0 := by
    ext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ ↦ mul_self_nonneg (linearTrialFun φ n x t₀ l))).mp hinit_zero j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hj
  have hZx_cont : ContinuousOn
      (fun t ↦ dotProduct ((linearResidualMatrix φ A t).mulVec x)
        ((linearResidualMatrix φ A t).mulVec x)) (Set.Icc t₀ T) := by
    simp only [dotProduct]
    exact continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuousOn_linearResidualMatrix_mulVec_entry hφ hA x j).mul
        (continuousOn_linearResidualMatrix_mulVec_entry hφ hA x j)
  have hZx_zero : ∀ t ∈ Set.Icc t₀ T, (linearResidualMatrix φ A t).mulVec x = 0 := by
    intro t ht_mem
    have hdot_zero : dotProduct ((linearResidualMatrix φ A t).mulVec x)
        ((linearResidualMatrix φ A t).mulVec x) = 0 := by
      by_contra hne
      have hpos_t : 0 < dotProduct ((linearResidualMatrix φ A t).mulVec x)
          ((linearResidualMatrix φ A t).mulVec x) :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _) (Ne.symm hne)
      have hint_pos := intervalIntegral.integral_pos ht hZx_cont
        (fun τ _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _) ⟨t, ht_mem, hpos_t⟩
      exact hint_pos.ne' hint_zero
    ext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ ↦ mul_self_nonneg (((linearResidualMatrix φ A t).mulVec x) l))).mp hdot_zero
      j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hj
  have hv_deriv : ∀ t ∈ Set.Icc t₀ T, ∀ j : Fin n,
      HasDerivWithinAt (fun s ↦ linearTrialFun φ n x s j)
        (linearTrialFun (fun i s ↦ deriv (φ i) s) n x t j) (Set.Icc t₀ T) t :=
    fun t _ j ↦ (hasDerivAt_linearTrialFun
      (fun i ↦ (hφ i).differentiable one_ne_zero t) n x j).hasDerivWithinAt
  have hv_eq : ∀ t ∈ Set.Icc t₀ T,
      linearTrialFun (fun i s ↦ deriv (φ i) s) n x t = (A t).mulVec (linearTrialFun φ n x t) := by
    intro t ht_mem
    have hz := hZx_zero t ht_mem
    rw [linearResidualMatrix_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← linearTrialFun_def,
      ← linearTrialFun_def, sub_eq_zero] at hz
    exact hz
  have hv_all_zero := eq_zero_of_homogeneous_linear_system_Icc hA hv0 hv_deriv hv_eq
  ext ⟨i, j⟩
  have hc_zero : (fun k : Fin m ↦ x (k, j)) = 0 := by
    refine hli (fun k ↦ x (k, j)) fun t ht_mem ↦ ?_
    have hvt := congrFun (hv_all_zero t ht_mem) j
    rw [linearTrialFun_apply, Pi.zero_apply] at hvt
    simpa [mul_comm] using hvt
  exact congrFun hc_zero i

/-- When `t₀ < T` and the scalar basis `φ` is linearly independent on `[t₀, T]`, the determinant of
`linearNormalMatrix φ A t₀ T` (`Q + Rᵀ R`) is a unit in `ℝ`. -/
theorem isUnit_det_linearNormalMatrix {φ : Fin m → ℝ → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ T : ℝ}
    (ht : t₀ < T) (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hA : ContinuousOn A (Set.Icc t₀ T))
    (hli : ∀ c : Fin m → ℝ, (∀ t ∈ Set.Icc t₀ T, ∑ i, c i * φ i t = 0) → c = 0) :
    IsUnit (linearNormalMatrix φ A t₀ T).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_linearNormalMatrix ht hφ hA hli).isUnit

/-! #### 6. Discrete Quadrature Least-Squares Objective (Algorithm 1) -/

/-- Discrete quadrature least-squares objective `𝓙(x)` from Algorithm 1. -/
noncomputable def discreteQuadratureObjective {m n k : ℕ}
    (φ : Fin m → ℝ → ℝ) (G : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (g : Fin n → ℝ)
    (tNodes : Fin k → ℝ) (t₀ : ℝ) (x : Fin m × Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : Fin k, dotProduct
      (linearTrialFun (fun i s ↦ deriv (φ i) s) n x (tNodes r) -
        G (tNodes r) (linearTrialFun φ n x (tNodes r)))
      (linearTrialFun (fun i s ↦ deriv (φ i) s) n x (tNodes r) -
        G (tNodes r) (linearTrialFun φ n x (tNodes r))) +
    (1 / 2 : ℝ) * dotProduct (linearTrialFun φ n x t₀ - g) (linearTrialFun φ n x t₀ - g)

/-- Definitional expansion of `discreteQuadratureObjective`. -/
theorem discreteQuadratureObjective_def {m n k : ℕ}
    (φ : Fin m → ℝ → ℝ) (G : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (g : Fin n → ℝ)
    (tNodes : Fin k → ℝ) (t₀ : ℝ) (x : Fin m × Fin n → ℝ) :
    discreteQuadratureObjective φ G g tNodes t₀ x =
      (1 / 2 : ℝ) * ∑ r : Fin k, dotProduct
          (linearTrialFun (fun i s ↦ deriv (φ i) s) n x (tNodes r) -
            G (tNodes r) (linearTrialFun φ n x (tNodes r)))
          (linearTrialFun (fun i s ↦ deriv (φ i) s) n x (tNodes r) -
            G (tNodes r) (linearTrialFun φ n x (tNodes r))) +
        (1 / 2 : ℝ) * dotProduct (linearTrialFun φ n x t₀ - g) (linearTrialFun φ n x t₀ - g) := by
  rfl

/-- Nonnegativity of the discrete quadrature least-squares objective `𝓙(x)`. -/
theorem discreteQuadratureObjective_nonneg {m n k : ℕ}
    (φ : Fin m → ℝ → ℝ) (G : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (g : Fin n → ℝ)
    (tNodes : Fin k → ℝ) (t₀ : ℝ) (x : Fin m × Fin n → ℝ) :
    0 ≤ discreteQuadratureObjective φ G g tNodes t₀ x := by
  rw [discreteQuadratureObjective_def]
  have hdot : ∀ v : Fin n → ℝ, 0 ≤ dotProduct v v :=
    fun v ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (v j)
  exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ ↦ hdot _))
    (mul_nonneg (by norm_num) (hdot _))

/-- Vanishing characterization of `discreteQuadratureObjective` (`𝓙(x) = 0`). -/
theorem discreteQuadratureObjective_eq_zero_iff {m n k : ℕ}
    (φ : Fin m → ℝ → ℝ) (G : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (g : Fin n → ℝ)
    (tNodes : Fin k → ℝ) (t₀ : ℝ) (x : Fin m × Fin n → ℝ) :
    discreteQuadratureObjective φ G g tNodes t₀ x = 0 ↔
      (∀ r : Fin k,
        linearTrialFun (fun i s ↦ deriv (φ i) s) n x (tNodes r) -
          G (tNodes r) (linearTrialFun φ n x (tNodes r)) = 0) ∧
        linearTrialFun φ n x t₀ = g := by
  rw [discreteQuadratureObjective_def]
  have hdot : ∀ v : Fin n → ℝ, 0 ≤ dotProduct v v :=
    fun v ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (v j)
  rw [add_eq_zero_iff_of_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ ↦ hdot _))
    (mul_nonneg (by norm_num) (hdot _))]
  simp only [mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hdot _]
  simp only [Finset.mem_univ, forall_true_left, dotProduct_self_eq_zero]
  exact and_congr_right fun _ ↦ sub_eq_zero

end KroneckerNormalEquations

end Papers.arxiv_2109_15133

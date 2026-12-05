module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alastair J. Clements, Nabil T. Fadai,
   "Agent-based modelling of sports riots", arXiv:2111.03437 (v1),
   https://arxiv.org/abs/2111.03437, DOI: https://doi.org/10.1016/j.physa.2022.127279. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03437.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Bernstein

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spatially Uniform Continuum Limit ODE and Steady-State Stability

Formalizes the spatially uniform continuum-limit ordinary differential equation system (Section 2.3)
and steady-state / linear stability analysis (Section 2.3.1) of Clements and Fadai
(`arXiv:2111.03437v1`).

## Main declarations

- `bernsteinBasis4`, `bernsteinBasis4_apply`, `sum_bernsteinBasis4`: fourth-degree Bernstein basis
  polynomials `B_{n,4}(x) = \binom{4}{n} x^n (1 - x)^{4 - n}` and partition of unity.
- `continuumReactionFlux`, `continuumReducedRhs`: coupled reaction flux (eq. (8)) and reduced
  scalar rioter ODE right-hand side after substituting `b = K - r` (eq. (10)).
- `IsContinuumOdeSolution`: differential-equation solution predicate on a time set `s`.
- `IsContinuumOdeSolution.totalDensity_hasDerivAt_zero`,
  `IsContinuumOdeSolution.totalDensity_eq`, `IsContinuumOdeSolution.rioter_hasDerivAt_reduced`:
  conservation of total population density `r(t) + b(t) = r(t₀) + b(t₀) := K` (eq. (9)) and
  reduction to the single ODE for `r(t)` (eq. (10)).
- `continuumReducedRhs_zero_nonneg`, `continuumReducedRhs_cap_nonpos`: inward-drift / forward
  invariance boundary conditions at `r = 0` and `r = K`.
- `mildUnrest_reducedRhs_eq`, `moderateUnrest_reducedRhs_eq`, `severeUnrest_reducedRhs_eq`:
  exact polynomial reductions for the three unrest regimes (eqs. (11)–(13)).
- `mildUnrest_steadyState_iff`, `mildUnrest_neg_on_Ioc`, `mildUnrest_deriv_zero`,
  `moderateUnrest_reducedRhs_factor`, `moderateUnrest_steadyState_iff`,
  `moderateUnrest_pos_on_Ioo_left`, `moderateUnrest_neg_on_Ioo_right`,
  `moderateUnrest_deriv_zero`, `moderateUnrest_deriv_midpoint`, `moderateUnrest_deriv_cap`,
  `severeUnrest_steadyState_iff`, `severeUnrest_pos_on_Ico`, `severeUnrest_deriv_cap`:
  complete steady-state classification and linear stability analysis on `[0, K]` (line 249).

## Source correspondence

- `Riots_art.tex` Section 2.3 (`\label{sec:CL}`, eqs. (8)–(10), lines 219–238).
- `Riots_art.tex` Section 2.3.1 (eqs. (11)–(13) and steady-state / linear stability analysis on
  line 249, lines 239–250).
-/

public section

namespace Papers.arxiv_2111_03437

/-- Fourth-degree Bernstein basis polynomial `B_{n,4}(x) = \binom{4}{n} x^n (1 - x)^{4 - n}`
for `n ∈ {0, 1, 2, 3, 4}` (eq. (15)). -/
noncomputable def bernsteinBasis4 (n : Fin 5) (x : ℝ) : ℝ :=
  (bernsteinPolynomial ℝ 4 n).eval x

theorem bernsteinBasis4_def :
    bernsteinBasis4 = fun (n : Fin 5) (x : ℝ) ↦ (bernsteinPolynomial ℝ 4 n).eval x := by
  ext n x
  rfl

@[simp]
theorem bernsteinBasis4_apply (n : Fin 5) (x : ℝ) :
    bernsteinBasis4 n x =
      (Nat.choose 4 n.val : ℝ) * x ^ n.val * (1 - x) ^ (4 - n.val) := by
  simp [bernsteinBasis4, bernsteinPolynomial]

/-- Non-negativity of the fourth-degree Bernstein basis polynomials on `[0, 1]`. -/
theorem bernsteinBasis4_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : Fin 5) :
    0 ≤ bernsteinBasis4 n x := by
  rw [bernsteinBasis4_apply]
  have h1 : (0 : ℝ) ≤ Nat.choose 4 n.val := Nat.cast_nonneg _
  have h2 : 0 ≤ x ^ n.val := pow_nonneg hx0 _
  have h3 : 0 ≤ (1 - x) ^ (4 - n.val) := pow_nonneg (sub_nonneg.mpr hx1) _
  exact mul_nonneg (mul_nonneg h1 h2) h3

/-- Partition of unity for the fourth-degree Bernstein basis: `∑_{n=0}^4 B_{n,4}(x) = 1`. -/
theorem sum_bernsteinBasis4 (x : ℝ) :
    ∑ n : Fin 5, bernsteinBasis4 n x = 1 := by
  simp only [Fin.sum_univ_five, bernsteinBasis4_apply]
  norm_num [Nat.choose]
  ring

/-- Net continuum reaction flux `f(r, b)` governing `dr/dt = -db/dt` in the spatially uniform
continuum limit (eq. (8)). -/
noncomputable def continuumReactionFlux (lamR lamD : Fin 5 → ℝ) (r b : ℝ) : ℝ :=
  b * ∑ n : Fin 5, lamR n * bernsteinBasis4 n r -
    r * ∑ n : Fin 5, lamD n * bernsteinBasis4 n b

theorem continuumReactionFlux_def :
    continuumReactionFlux = fun lamR lamD r b ↦
      b * ∑ n : Fin 5, lamR n * bernsteinBasis4 n r -
        r * ∑ n : Fin 5, lamD n * bernsteinBasis4 n b := by
  ext lamR lamD r b
  rfl

@[simp]
theorem continuumReactionFlux_apply (lamR lamD : Fin 5 → ℝ) (r b : ℝ) :
    continuumReactionFlux lamR lamD r b =
      b * ∑ n : Fin 5, lamR n * bernsteinBasis4 n r -
        r * ∑ n : Fin 5, lamD n * bernsteinBasis4 n b := by
  rfl

/-- Reduced scalar right-hand side `g(r) = f(r, K - r)` for the rioter density ODE after
eliminating `b(t) = K - r(t)` (eq. (10)). -/
noncomputable def continuumReducedRhs (lamR lamD : Fin 5 → ℝ) (K r : ℝ) : ℝ :=
  continuumReactionFlux lamR lamD r (K - r)

theorem continuumReducedRhs_def :
    continuumReducedRhs = fun lamR lamD K r ↦
      continuumReactionFlux lamR lamD r (K - r) := by
  ext lamR lamD K r
  rfl

@[simp]
theorem continuumReducedRhs_apply (lamR lamD : Fin 5 → ℝ) (K r : ℝ) :
    continuumReducedRhs lamR lamD K r =
      continuumReactionFlux lamR lamD r (K - r) := by
  rfl

/-- Solution predicate for the coupled spatially uniform continuum ODE system (eq. (8)) on a
time set `s ⊆ ℝ`. -/
def IsContinuumOdeSolution (lamR lamD : Fin 5 → ℝ) (r b : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt r (continuumReactionFlux lamR lamD (r t) (b t)) t ∧
      HasDerivAt b (-continuumReactionFlux lamR lamD (r t) (b t)) t

theorem isContinuumOdeSolution_iff {lamR lamD : Fin 5 → ℝ} {r b : ℝ → ℝ} {s : Set ℝ} :
    IsContinuumOdeSolution lamR lamD r b s ↔
      ∀ t ∈ s,
        HasDerivAt r (continuumReactionFlux lamR lamD (r t) (b t)) t ∧
          HasDerivAt b (-continuumReactionFlux lamR lamD (r t) (b t)) t :=
  Iff.rfl

/-- Along any solution of the spatially uniform continuum ODE, the total population density
`r(t) + b(t)` has zero time derivative at every `t ∈ s`. -/
theorem IsContinuumOdeSolution.totalDensity_hasDerivAt_zero {lamR lamD : Fin 5 → ℝ}
    {r b : ℝ → ℝ} {s : Set ℝ} (hsol : IsContinuumOdeSolution lamR lamD r b s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun u ↦ r u + b u) 0 t := by
  obtain ⟨hr, hb⟩ := hsol t ht
  simpa using hr.fun_add hb

/-- Conservation of total population density `r(t) + b(t) = r(t₀) + b(t₀)` on any compact interval
`[t₀, t₁]` (eq. (9)). -/
theorem IsContinuumOdeSolution.totalDensity_eq {lamR lamD : Fin 5 → ℝ}
    {r b : ℝ → ℝ} {t₀ t₁ : ℝ} (hsol : IsContinuumOdeSolution lamR lamD r b (Set.Icc t₀ t₁))
    (ht₀₁ : t₀ ≤ t₁) {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    r t + b t = r t₀ + b t₀ := by
  have hle : ‖(r t + b t) - (r t₀ + b t₀)‖ ≤ 0 * ‖t - t₀‖ :=
    (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hsol.totalDensity_hasDerivAt_zero hu).hasDerivWithinAt)
      (fun _ _ ↦ by simp) (Set.left_mem_Icc.mpr ht₀₁) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- With conserved total density `K := r(t₀) + b(t₀)`, any continuum ODE solution satisfies
`b(t) = K - r(t)` and the reduced scalar ODE `dr/dt = continuumReducedRhs lamR lamD K (r t)`
(eq. (10)). -/
theorem IsContinuumOdeSolution.rioter_hasDerivAt_reduced {lamR lamD : Fin 5 → ℝ}
    {r b : ℝ → ℝ} {t₀ t₁ : ℝ} (hsol : IsContinuumOdeSolution lamR lamD r b (Set.Icc t₀ t₁))
    (ht₀₁ : t₀ ≤ t₁) {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    b t = (r t₀ + b t₀) - r t ∧
      HasDerivAt r (continuumReducedRhs lamR lamD (r t₀ + b t₀) (r t)) t := by
  have hcons : r t + b t = r t₀ + b t₀ := hsol.totalDensity_eq ht₀₁ ht
  have hb : b t = (r t₀ + b t₀) - r t := by linarith
  refine ⟨hb, ?_⟩
  obtain ⟨hr, _⟩ := hsol t ht
  rw [continuumReducedRhs_apply, ← hb]
  exact hr

/-- Boundary evaluation at `r = 0`: `continuumReducedRhs lamR lamD K 0 = K * lamR 0`. -/
theorem continuumReducedRhs_zero (lamR lamD : Fin 5 → ℝ) (K : ℝ) :
    continuumReducedRhs lamR lamD K 0 = K * lamR 0 := by
  simp only [continuumReducedRhs_apply, continuumReactionFlux_apply,
    Fin.sum_univ_five, bernsteinBasis4_apply]
  norm_num [Nat.choose]

/-- Boundary evaluation at `r = K`: `continuumReducedRhs lamR lamD K K = -K * lamD 0`. -/
theorem continuumReducedRhs_cap (lamR lamD : Fin 5 → ℝ) (K : ℝ) :
    continuumReducedRhs lamR lamD K K = -K * lamD 0 := by
  simp only [continuumReducedRhs_apply, continuumReactionFlux_apply,
    Fin.sum_univ_five, bernsteinBasis4_apply]
  norm_num [Nat.choose]

/-- Inward drift at `r = 0`: when `0 ≤ K` and `0 ≤ lamR 0`,
`0 ≤ continuumReducedRhs lamR lamD K 0`. -/
theorem continuumReducedRhs_zero_nonneg {lamR lamD : Fin 5 → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hR0 : 0 ≤ lamR 0) :
    0 ≤ continuumReducedRhs lamR lamD K 0 := by
  rw [continuumReducedRhs_zero]
  exact mul_nonneg hK hR0

/-- Inward drift at `r = K`: when `0 ≤ K` and `0 ≤ lamD 0`,
`continuumReducedRhs lamR lamD K K ≤ 0`. -/
theorem continuumReducedRhs_cap_nonpos {lamR lamD : Fin 5 → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hD0 : 0 ≤ lamD 0) :
    continuumReducedRhs lamR lamD K K ≤ 0 := by
  rw [continuumReducedRhs_cap]
  nlinarith

/-- Reduced rioter ODE right-hand side in the Mild Unrest regime (eq. (11)). -/
theorem mildUnrest_reducedRhs_eq (K r : ℝ) :
    continuumReducedRhs mildRecruitmentRate mildDefectionRate K r =
      (K - r) * r ^ 2 * (3 * r ^ 2 - 8 * r + 6) - r := by
  simp [Fin.sum_univ_five]
  norm_num [Nat.choose]
  ring

/-- Reduced rioter ODE right-hand side in the Moderate Unrest regime (eq. (12)). -/
theorem moderateUnrest_reducedRhs_eq (K r : ℝ) :
    continuumReducedRhs moderateRecruitmentRate moderateDefectionRate K r =
      (K - r) * (1 - (1 - r) ^ 4) - r * (1 - (1 - K + r) ^ 4) := by
  simp [Fin.sum_univ_five]
  norm_num [Nat.choose]
  ring

/-- Reduced rioter ODE right-hand side in the Severe Unrest regime (eq. (13)). -/
theorem severeUnrest_reducedRhs_eq (K r : ℝ) :
    continuumReducedRhs severeRecruitmentRate severeDefectionRate K r =
      (K - r) - r * (K - r) ^ 2 * (3 * (K - r) ^ 2 - 8 * (K - r) + 6) := by
  simp [Fin.sum_univ_five]
  norm_num [Nat.choose]
  ring

/-- Symmetry relating the Severe Unrest and Mild Unrest reduced right-hand sides under the
sub-population swap `r ↦ K - r`. -/
theorem severeUnrest_eq_neg_mild (K r : ℝ) :
    continuumReducedRhs severeRecruitmentRate severeDefectionRate K r =
      -continuumReducedRhs mildRecruitmentRate mildDefectionRate K (K - r) := by
  rw [severeUnrest_reducedRhs_eq, mildUnrest_reducedRhs_eq]
  ring

private lemma mild_quadratic_pos (r : ℝ) :
    0 < 3 * r ^ 2 - 8 * r + 6 := by
  nlinarith [sq_nonneg (r - 4 / 3)]

private lemma mild_unit_bound_pos (r : ℝ) :
    0 < 1 - r * (1 - r) * (3 * r ^ 2 - 8 * r + 6) := by
  have h1 : 0 ≤ (r ^ 2 - 11 / 6 * r + 1 / 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (r - 3 / 11) ^ 2 := sq_nonneg _
  nlinarith

private lemma mild_rhs_neg_of_Ioc {K r : ℝ} (hK1 : K ≤ 1) (hr0 : 0 < r) (hrK : r ≤ K) :
    (K - r) * r ^ 2 * (3 * r ^ 2 - 8 * r + 6) - r < 0 := by
  have hq : 0 < 3 * r ^ 2 - 8 * r + 6 := mild_quadratic_pos r
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr1 : r ≤ 1 := hrK.trans hK1
  have hKR : K - r ≤ 1 - r := by linarith
  have hstep1 : (K - r) * r ^ 2 * (3 * r ^ 2 - 8 * r + 6) ≤
      (1 - r) * r ^ 2 * (3 * r ^ 2 - 8 * r + 6) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKR hr2.le) hq.le
  have hub : 0 < 1 - r * (1 - r) * (3 * r ^ 2 - 8 * r + 6) := mild_unit_bound_pos r
  have hstep2 : (1 - r) * r ^ 2 * (3 * r ^ 2 - 8 * r + 6) - r =
      -r * (1 - r * (1 - r) * (3 * r ^ 2 - 8 * r + 6)) := by
    ring
  nlinarith

private lemma mild_rhs_hasDerivAt (K r : ℝ) :
    HasDerivAt (fun x ↦ (K - x) * x ^ 2 * (3 * x ^ 2 - 8 * x + 6) - x)
      (-r ^ 2 * (3 * r ^ 2 - 8 * r + 6) + (K - r) * (2 * r) * (3 * r ^ 2 - 8 * r + 6) +
        (K - r) * r ^ 2 * (6 * r - 8) - 1) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ K - x) (-1) r := by
    simpa using (hasDerivAt_const r K).fun_sub (hasDerivAt_id r)
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h3 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 - 8 * x + 6) (6 * r - 8) r := by
    have hp2 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (3 * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul 3
    have hp1 : HasDerivAt (fun x : ℝ ↦ 8 * x) 8 r := by
      simpa using (hasDerivAt_id r).const_mul 8
    convert (hp2.fun_sub hp1).add_const 6 using 1
    ring
  have h12 : HasDerivAt (fun x : ℝ ↦ (K - x) * x ^ 2) (-1 * r ^ 2 + (K - r) * (2 * r)) r :=
    h1.fun_mul h2
  have h123 : HasDerivAt (fun x : ℝ ↦ (K - x) * x ^ 2 * (3 * x ^ 2 - 8 * x + 6))
      ((-1 * r ^ 2 + (K - r) * (2 * r)) * (3 * r ^ 2 - 8 * r + 6) +
        (K - r) * r ^ 2 * (6 * r - 8)) r :=
    h12.fun_mul h3
  convert h123.fun_sub (hasDerivAt_id r) using 1
  · funext x; simp
  · ring

/-- In the Mild Unrest regime (`K ≤ 1`), the rioter drift is strictly negative on `(0, K]`. -/
theorem mildUnrest_neg_on_Ioc {K r : ℝ} (hK1 : K ≤ 1) (hr : r ∈ Set.Ioc 0 K) :
    continuumReducedRhs mildRecruitmentRate mildDefectionRate K r < 0 := by
  rw [mildUnrest_reducedRhs_eq]
  exact mild_rhs_neg_of_Ioc hK1 hr.1 hr.2

/-- In the Mild Unrest regime (`K ≤ 1`), `r = 0` (i.e. `(r, b) = (0, K)`) is the unique steady
state in `[0, K]`. -/
theorem mildUnrest_steadyState_iff {K r : ℝ} (hK1 : K ≤ 1) (hr : r ∈ Set.Icc 0 K) :
    continuumReducedRhs mildRecruitmentRate mildDefectionRate K r = 0 ↔ r = 0 := by
  constructor
  · intro h
    by_contra hne
    have hr0 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hne)
    exact (mildUnrest_neg_on_Ioc hK1 ⟨hr0, hr.2⟩).ne h
  · rintro rfl
    rw [mildUnrest_reducedRhs_eq]
    ring

/-- Linearization derivative at the all-bystander steady state `r = 0` in the Mild Unrest regime:
`g'(0) = -1 < 0` (linearly stable). -/
theorem mildUnrest_deriv_zero (K : ℝ) :
    deriv (continuumReducedRhs mildRecruitmentRate mildDefectionRate K) 0 = -1 := by
  have heq : continuumReducedRhs mildRecruitmentRate mildDefectionRate K =
      fun x ↦ (K - x) * x ^ 2 * (3 * x ^ 2 - 8 * x + 6) - x := by
    funext x
    exact mildUnrest_reducedRhs_eq K x
  rw [heq, (mild_rhs_hasDerivAt K 0).deriv]
  norm_num

theorem mildUnrest_linearlyStable_zero (K : ℝ) :
    deriv (continuumReducedRhs mildRecruitmentRate mildDefectionRate K) 0 < 0 := by
  rw [mildUnrest_deriv_zero]
  norm_num

private lemma moderate_rhs_factor (K r : ℝ) :
    (K - r) * (1 - (1 - r) ^ 4) - r * (1 - (1 - K + r) ^ 4) =
      r * (K - r) * (2 * r - K) * (-6 + 4 * K - K ^ 2 + r * (K - r)) := by
  ring

private lemma moderate_fourth_factor_neg {K r : ℝ} (hK0 : 0 ≤ K) (hK1 : K ≤ 1)
    (hr0 : 0 ≤ r) (hrK : r ≤ K) :
    -6 + 4 * K - K ^ 2 + r * (K - r) < 0 := by
  have hprod : r * (K - r) ≤ 1 := by nlinarith
  have hKsq : 0 ≤ K ^ 2 := sq_nonneg K
  linarith

private lemma moderate_rhs_hasDerivAt (K r : ℝ) :
    HasDerivAt (fun x ↦ (K - x) * (1 - (1 - x) ^ 4) - x * (1 - (1 - K + x) ^ 4))
      (-(1 - (1 - r) ^ 4) + (K - r) * (4 * (1 - r) ^ 3) -
        (1 - (1 - K + r) ^ 4) - r * (-4 * (1 - K + r) ^ 3)) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ K - x) (-1) r := by
    simpa using (hasDerivAt_const r K).fun_sub (hasDerivAt_id r)
  have h1r : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := by
    simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)
  have h1r4 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 4) (4 * (1 - r) ^ 3 * (-1)) r := by
    simpa using h1r.fun_pow 4
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - (1 - x) ^ 4) (4 * (1 - r) ^ 3) r := by
    convert (hasDerivAt_const r (1 : ℝ)).fun_sub h1r4 using 1
    ring
  have hKr : HasDerivAt (fun x : ℝ ↦ 1 - K + x) 1 r := by
    simpa using (hasDerivAt_const r (1 - K)).fun_add (hasDerivAt_id r)
  have hKr4 : HasDerivAt (fun x : ℝ ↦ (1 - K + x) ^ 4) (4 * (1 - K + r) ^ 3 * 1) r := by
    simpa using hKr.fun_pow 4
  have h3 : HasDerivAt (fun x : ℝ ↦ 1 - (1 - K + x) ^ 4) (-4 * (1 - K + r) ^ 3) r := by
    convert (hasDerivAt_const r (1 : ℝ)).fun_sub hKr4 using 1
    ring
  convert (h1.fun_mul h2).fun_sub ((hasDerivAt_id r).fun_mul h3) using 1
  · funext x; simp
  · simp only [id_eq]; ring

/-- Exact polynomial factorization of the Moderate Unrest reduced ODE right-hand side. -/
theorem moderateUnrest_reducedRhs_factor (K r : ℝ) :
    continuumReducedRhs moderateRecruitmentRate moderateDefectionRate K r =
      r * (K - r) * (2 * r - K) * (-6 + 4 * K - K ^ 2 + r * (K - r)) := by
  rw [moderateUnrest_reducedRhs_eq, moderate_rhs_factor]

/-- In the Moderate Unrest regime (`0 < K ≤ 1`), the rioter drift is strictly positive on
`(0, K / 2)`. -/
theorem moderateUnrest_pos_on_Ioo_left {K r : ℝ} (hK0 : 0 < K) (hK1 : K ≤ 1)
    (hr : r ∈ Set.Ioo 0 (K / 2)) :
    0 < continuumReducedRhs moderateRecruitmentRate moderateDefectionRate K r := by
  rw [moderateUnrest_reducedRhs_factor]
  have hrK : r ≤ K := by linarith [hr.1, hr.2]
  have h4 : -6 + 4 * K - K ^ 2 + r * (K - r) < 0 :=
    moderate_fourth_factor_neg hK0.le hK1 hr.1.le hrK
  have h12 : 0 < r * (K - r) := mul_pos hr.1 (by linarith [hr.2])
  have h123 : r * (K - r) * (2 * r - K) < 0 :=
    mul_neg_of_pos_of_neg h12 (by linarith [hr.2])
  exact mul_pos_of_neg_of_neg h123 h4

/-- In the Moderate Unrest regime (`0 < K ≤ 1`), the rioter drift is strictly negative on
`(K / 2, K)`. -/
theorem moderateUnrest_neg_on_Ioo_right {K r : ℝ} (hK0 : 0 < K) (hK1 : K ≤ 1)
    (hr : r ∈ Set.Ioo (K / 2) K) :
    continuumReducedRhs moderateRecruitmentRate moderateDefectionRate K r < 0 := by
  rw [moderateUnrest_reducedRhs_factor]
  have hr0 : 0 < r := by linarith [hK0, hr.1]
  have h4 : -6 + 4 * K - K ^ 2 + r * (K - r) < 0 :=
    moderate_fourth_factor_neg hK0.le hK1 hr0.le hr.2.le
  have h123 : 0 < r * (K - r) * (2 * r - K) :=
    mul_pos (mul_pos hr0 (by linarith [hr.2])) (by linarith [hr.1])
  exact mul_neg_of_pos_of_neg h123 h4

/-- In the Moderate Unrest regime (`0 < K ≤ 1`), the steady states in `[0, K]` are precisely
`r = 0`, `r = K / 2`, and `r = K` (corresponding to `(0, K)`, `(K / 2, K / 2)`, `(K, 0)`). -/
theorem moderateUnrest_steadyState_iff {K r : ℝ} (hK0 : 0 < K) (hK1 : K ≤ 1)
    (hr : r ∈ Set.Icc 0 K) :
    continuumReducedRhs moderateRecruitmentRate moderateDefectionRate K r = 0 ↔
      r = 0 ∨ r = K / 2 ∨ r = K := by
  rw [moderateUnrest_reducedRhs_factor]
  have h4 : -6 + 4 * K - K ^ 2 + r * (K - r) ≠ 0 :=
    (moderate_fourth_factor_neg hK0.le hK1 hr.1 hr.2).ne
  simp only [mul_eq_zero, h4, or_false]
  constructor
  · rintro ((h0 | hK) | hmid)
    · exact Or.inl h0
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (by ring)
    · exact Or.inl (Or.inr (sub_self r))

/-- Linearization derivative at `r = 0` in the Moderate Unrest regime:
`g'(0) = K^2 (6 - 4 K + K^2) > 0` (linearly unstable for `0 < K`). -/
theorem moderateUnrest_deriv_zero (K : ℝ) :
    deriv (continuumReducedRhs moderateRecruitmentRate moderateDefectionRate K) 0 =
      K ^ 2 * (6 - 4 * K + K ^ 2) := by
  have heq : continuumReducedRhs moderateRecruitmentRate moderateDefectionRate K =
      fun x ↦ (K - x) * (1 - (1 - x) ^ 4) - x * (1 - (1 - K + x) ^ 4) := by
    funext x
    exact moderateUnrest_reducedRhs_eq K x
  rw [heq, (moderate_rhs_hasDerivAt K 0).deriv]
  ring

theorem moderateUnrest_unstable_zero {K : ℝ} (hK0 : 0 < K) :
    0 < deriv (continuumReducedRhs moderateRecruitmentRate moderateDefectionRate K) 0 := by
  rw [moderateUnrest_deriv_zero]
  have hK2 : 0 < K ^ 2 := sq_pos_of_pos hK0
  have hq : 0 < 6 - 4 * K + K ^ 2 := by nlinarith [sq_nonneg (K - 2)]
  exact mul_pos hK2 hq

/-- Linearization derivative at the coexistence steady state `r = K / 2` in the Moderate Unrest
regime: `g'(K / 2) = -K^2 (3 - 2 K + 3 K^2 / 8) < 0` (linearly stable for `0 < K`). -/
theorem moderateUnrest_deriv_midpoint (K : ℝ) :
    deriv (continuumReducedRhs moderateRecruitmentRate moderateDefectionRate K) (K / 2) =
      -K ^ 2 * (3 - 2 * K + 3 * K ^ 2 / 8) := by
  have heq : continuumReducedRhs moderateRecruitmentRate moderateDefectionRate K =
      fun x ↦ (K - x) * (1 - (1 - x) ^ 4) - x * (1 - (1 - K + x) ^ 4) := by
    funext x
    exact moderateUnrest_reducedRhs_eq K x
  rw [heq, (moderate_rhs_hasDerivAt K (K / 2)).deriv]
  ring

theorem moderateUnrest_linearlyStable_midpoint {K : ℝ} (hK0 : 0 < K) :
    deriv (continuumReducedRhs moderateRecruitmentRate moderateDefectionRate K) (K / 2) < 0 := by
  rw [moderateUnrest_deriv_midpoint]
  have hK2 : 0 < K ^ 2 := sq_pos_of_pos hK0
  have hq : 0 < 3 - 2 * K + 3 * K ^ 2 / 8 := by nlinarith [sq_nonneg (K - 8 / 3)]
  nlinarith

/-- Linearization derivative at `r = K` in the Moderate Unrest regime:
`g'(K) = K^2 (6 - 4 K + K^2) > 0` (linearly unstable for `0 < K`). -/
theorem moderateUnrest_deriv_cap (K : ℝ) :
    deriv (continuumReducedRhs moderateRecruitmentRate moderateDefectionRate K) K =
      K ^ 2 * (6 - 4 * K + K ^ 2) := by
  have heq : continuumReducedRhs moderateRecruitmentRate moderateDefectionRate K =
      fun x ↦ (K - x) * (1 - (1 - x) ^ 4) - x * (1 - (1 - K + x) ^ 4) := by
    funext x
    exact moderateUnrest_reducedRhs_eq K x
  rw [heq, (moderate_rhs_hasDerivAt K K).deriv]
  ring

theorem moderateUnrest_unstable_cap {K : ℝ} (hK0 : 0 < K) :
    0 < deriv (continuumReducedRhs moderateRecruitmentRate moderateDefectionRate K) K := by
  rw [moderateUnrest_deriv_cap]
  have hK2 : 0 < K ^ 2 := sq_pos_of_pos hK0
  have hq : 0 < 6 - 4 * K + K ^ 2 := by nlinarith [sq_nonneg (K - 2)]
  exact mul_pos hK2 hq

/-- In the Severe Unrest regime (`K ≤ 1`), the rioter drift is strictly positive on `[0, K)`. -/
theorem severeUnrest_pos_on_Ico {K r : ℝ} (hK1 : K ≤ 1) (hr : r ∈ Set.Ico 0 K) :
    0 < continuumReducedRhs severeRecruitmentRate severeDefectionRate K r := by
  rw [severeUnrest_eq_neg_mild]
  have hkr : K - r ∈ Set.Ioc 0 K := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  linarith [mildUnrest_neg_on_Ioc hK1 hkr]

/-- In the Severe Unrest regime (`K ≤ 1`), `r = K` (i.e. `(r, b) = (K, 0)`) is the unique steady
state in `[0, K]`. -/
theorem severeUnrest_steadyState_iff {K r : ℝ} (hK1 : K ≤ 1) (hr : r ∈ Set.Icc 0 K) :
    continuumReducedRhs severeRecruitmentRate severeDefectionRate K r = 0 ↔ r = K := by
  rw [severeUnrest_eq_neg_mild, neg_eq_zero]
  have hkr : K - r ∈ Set.Icc 0 K := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  rw [mildUnrest_steadyState_iff hK1 hkr]
  constructor <;> intro h <;> linarith

/-- Linearization derivative at the all-rioter steady state `r = K` in the Severe Unrest regime:
`g'(K) = -1 < 0` (linearly stable). -/
theorem severeUnrest_deriv_cap (K : ℝ) :
    deriv (continuumReducedRhs severeRecruitmentRate severeDefectionRate K) K = -1 := by
  have heq : continuumReducedRhs severeRecruitmentRate severeDefectionRate K =
      fun x ↦ -((K - (K - x)) * (K - x) ^ 2 * (3 * (K - x) ^ 2 - 8 * (K - x) + 6) - (K - x)) := by
    funext x
    rw [severeUnrest_eq_neg_mild, mildUnrest_reducedRhs_eq]
  have hsub : HasDerivAt (fun x : ℝ ↦ K - x) (-1) K := by
    simpa using (hasDerivAt_const K K).fun_sub (hasDerivAt_id K)
  have hcomp : HasDerivAt
      (fun x ↦ -((K - (K - x)) * (K - x) ^ 2 * (3 * (K - x) ^ 2 - 8 * (K - x) + 6) - (K - x)))
      (-((-(K - K) ^ 2 * (3 * (K - K) ^ 2 - 8 * (K - K) + 6) +
        (K - (K - K)) * (2 * (K - K)) * (3 * (K - K) ^ 2 - 8 * (K - K) + 6) +
        (K - (K - K)) * (K - K) ^ 2 * (6 * (K - K) - 8) - 1) * (-1))) K :=
    HasDerivAt.fun_neg ((mild_rhs_hasDerivAt K (K - K)).comp K hsub)
  rw [heq, hcomp.deriv]
  norm_num

theorem severeUnrest_linearlyStable_cap (K : ℝ) :
    deriv (continuumReducedRhs severeRecruitmentRate severeDefectionRate K) K < 0 := by
  rw [severeUnrest_deriv_cap]
  norm_num

end Papers.arxiv_2111_03437

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Petr N. Vabishchevich, "Some methods for solving equations
with an operator function and applications for problems with a fractional power
of an operator", arXiv:2105.10432 (2021-05-21), https://arxiv.org/abs/2105.10432.
Original paper copyright (c) 2021 Petr N. Vabishchevich, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2105_10432.GeneralEstimates

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Rational and Exponential-Sum Operator Approximations

Rational approximations and exponential-sum (ES) approximations for operator equations
$f(A) u = \varphi$ on real Hilbert spaces, including spectral representation, positivity,
monotonicity, auxiliary generalized linear/evolutionary problems, shifted Cauchy representations,
and total error bounds combining function approximation error with auxiliary-problem solver error,
for `arXiv:2105.10432`, Sections 3.1–3.2.

## Main declarations

- `Papers.arxiv_2105_10432.rationalApproxFun`, `Papers.arxiv_2105_10432.rationalApproxFun_def`,
  `Papers.arxiv_2105_10432.rationalApproxOp`, `Papers.arxiv_2105_10432.rationalApproxOp_def`,
  `Papers.arxiv_2105_10432.rationalApproxOp_apply`,
  `Papers.arxiv_2105_10432.rationalApproxOp_eq_cfc`,
  `Papers.arxiv_2105_10432.rationalApproxOp_eq_cfc_of_smul_one_le`,
  `Papers.arxiv_2105_10432.rationalApproxOp_eq_cfc_of_minEigenvalue_pos`: rational approximation
  function $r(\mu) = \sum_i a_i (b_i + \mu)^{-1}$ and operator
  $r(A) = \sum_i a_i (b_i I + A)^{-1}$.
- `Papers.arxiv_2105_10432.isSelfAdjoint_rationalApproxOp`,
  `Papers.arxiv_2105_10432.isStrictlyPositive_rationalApproxOp_of_smul_one_le`,
  `Papers.arxiv_2105_10432.isStrictlyPositive_rationalApproxOp`,
  `Papers.arxiv_2105_10432.rationalApproxOp_mul_self_adjoint`,
  `Papers.arxiv_2105_10432.strictAntiOn_rationalApproxFun`: self-adjointness, strict positivity,
  commutation $r(A) A = A r^*(A)$, and strict antitonicity on $(0, \infty)$.
- `Papers.arxiv_2105_10432.rationalApproxOp_apply_eq_sum_of_spectrum`,
  `Papers.arxiv_2105_10432.rationalApproxOp_apply_eq_sum_of_smul_one_le`,
  `Papers.arxiv_2105_10432.rationalApproxOp_apply_eq_sum`: auxiliary linear subproblems
  $(b_i I + A) w_i = \varphi$ and $r(A)\varphi = \sum_i a_i w_i$.
- `Papers.arxiv_2105_10432.rationalAuxOp`, `Papers.arxiv_2105_10432.rationalAuxOp_def`,
  `Papers.arxiv_2105_10432.rationalAuxOp_eq_cfc`,
  `Papers.arxiv_2105_10432.isStrictlyPositive_rationalAuxOp_of_nonneg`,
  `Papers.arxiv_2105_10432.isStrictlyPositive_rationalAuxOp`,
  `Papers.arxiv_2105_10432.smul_add_rationalAuxOp_apply_eq_iff`,
  `Papers.arxiv_2105_10432.smul_add_rationalAuxOp_apply_eq_iff_of_minEigenvalue`,
  `Papers.arxiv_2105_10432.rationalApproxOp_rationalAuxOp_apply_eq_sum`: generalized
  operator $g(A) = (I + g_1 A)(g_2 I + g_3 A)^{-1}$, strict positivity, and generalized
  subproblem equivalence.
- `Papers.arxiv_2105_10432.norm_approx_rational_sub_rationalApproxOp_le`,
  `Papers.arxiv_2105_10432.norm_approx_rational_sub_exact_le`,
  `Papers.arxiv_2105_10432.norm_approx_rational_sub_sol_le`: subproblem perturbation bound and
  total error estimate for approximate rational solutions.
- `Papers.arxiv_2105_10432.expSumFun`, `Papers.arxiv_2105_10432.expSumFun_def`,
  `Papers.arxiv_2105_10432.expSumOp`, `Papers.arxiv_2105_10432.expSumOp_def`,
  `Papers.arxiv_2105_10432.expSumOp_apply`, `Papers.arxiv_2105_10432.expSumOp_eq_cfc`,
  `Papers.arxiv_2105_10432.isSelfAdjoint_expSumOp`,
  `Papers.arxiv_2105_10432.isStrictlyPositive_expSumOp`,
  `Papers.arxiv_2105_10432.expSumOp_mul_self_adjoint`,
  `Papers.arxiv_2105_10432.strictAnti_expSumFun`,
  `Papers.arxiv_2105_10432.strictAntiOn_expSumFun`: exponential-sum function
  $r(\mu) = \sum_i a_i \exp(-b_i \mu)$ and operator $r(A) = \sum_i a_i \exp(-b_i A)$, with
  spectral positivity, commutation, and monotonicity.
- `Papers.arxiv_2105_10432.hasDerivAt_exp_neg_smul_apply`,
  `Papers.arxiv_2105_10432.eq_exp_neg_smul_apply_of_hasDerivAt`,
  `Papers.arxiv_2105_10432.expSumOp_apply_eq_sum_of_hasDerivAt`,
  `Papers.arxiv_2105_10432.deriv_exp_neg_smul_rationalAuxOp_eq`,
  `Papers.arxiv_2105_10432.eq_exp_neg_smul_rationalAuxOp_apply_of_hasDerivAt`,
  `Papers.arxiv_2105_10432.expSumOp_rationalAuxOp_apply_eq_sum_of_hasDerivAt`,
  `Papers.arxiv_2105_10432.expSumOp_eq_shifted`,
  `Papers.arxiv_2105_10432.expSumOp_apply_eq_shifted_sum_of_hasDerivAt`: Cauchy problem
  existence and uniqueness for $dw/dt + A w = 0$, generalized ODE
  $(g_2 I + g_3 A) dw/dt + (I + g_1 A) w = 0$, and $\delta$-shifted Cauchy representation
  $dw/dt + (A - \delta I) w = 0$.
- `Papers.arxiv_2105_10432.norm_approx_expSum_sub_expSumOp_le_expSumFun`,
  `Papers.arxiv_2105_10432.norm_approx_expSum_sub_expSumOp_le`,
  `Papers.arxiv_2105_10432.norm_approx_expSum_sub_exact_le`,
  `Papers.arxiv_2105_10432.norm_approx_expSum_sub_sol_le`: subproblem perturbation bounds and
  total error estimate for approximate ES solutions.

## Source correspondence

`apprOper.tex` (Sections 3.1–3.2, `arXiv:2105.10432`):
- ``–``: `Papers.arxiv_2105_10432.rationalApproxFun`,
  `Papers.arxiv_2105_10432.rationalApproxOp`.
- ``: `Papers.arxiv_2105_10432.isSelfAdjoint_rationalApproxOp`,
  `Papers.arxiv_2105_10432.isStrictlyPositive_rationalApproxOp`,
  `Papers.arxiv_2105_10432.rationalApproxOp_mul_self_adjoint`,
  `Papers.arxiv_2105_10432.strictAntiOn_rationalApproxFun`.
- ``–``: `Papers.arxiv_2105_10432.rationalApproxOp_apply_eq_sum`.
- ``: `Papers.arxiv_2105_10432.rationalAuxOp`,
  `Papers.arxiv_2105_10432.isStrictlyPositive_rationalAuxOp`,
  `Papers.arxiv_2105_10432.rationalAuxOp_eq_cfc`,
  `Papers.arxiv_2105_10432.smul_add_rationalAuxOp_apply_eq_iff`.
- ``–`` & ``:
  `Papers.arxiv_2105_10432.norm_approx_rational_sub_rationalApproxOp_le`,
  `Papers.arxiv_2105_10432.norm_approx_rational_sub_exact_le`,
  `Papers.arxiv_2105_10432.norm_approx_rational_sub_sol_le`.
- ``: `Papers.arxiv_2105_10432.expSumFun`, `Papers.arxiv_2105_10432.expSumOp`,
  `Papers.arxiv_2105_10432.expSumOp_eq_cfc`,
  `Papers.arxiv_2105_10432.isStrictlyPositive_expSumOp`,
  `Papers.arxiv_2105_10432.expSumOp_mul_self_adjoint`,
  `Papers.arxiv_2105_10432.strictAntiOn_expSumFun`.
- ``–``: `Papers.arxiv_2105_10432.hasDerivAt_exp_neg_smul_apply`,
  `Papers.arxiv_2105_10432.eq_exp_neg_smul_apply_of_hasDerivAt`,
  `Papers.arxiv_2105_10432.expSumOp_apply_eq_sum_of_hasDerivAt`.
- ``: `Papers.arxiv_2105_10432.deriv_exp_neg_smul_rationalAuxOp_eq`,
  `Papers.arxiv_2105_10432.eq_exp_neg_smul_rationalAuxOp_apply_of_hasDerivAt`.
- ``–``: `Papers.arxiv_2105_10432.expSumOp_eq_shifted`,
  `Papers.arxiv_2105_10432.expSumOp_apply_eq_shifted_sum_of_hasDerivAt`.
- ``–`` & ``:
  `Papers.arxiv_2105_10432.norm_approx_expSum_sub_expSumOp_le_expSumFun`,
  `Papers.arxiv_2105_10432.norm_approx_expSum_sub_expSumOp_le`,
  `Papers.arxiv_2105_10432.norm_approx_expSum_sub_exact_le`,
  `Papers.arxiv_2105_10432.norm_approx_expSum_sub_sol_le`.

## Formalization Notes

- For `m = 0`, the empty sum in `` or `` is `0`, which is neither strictly
  positive nor strictly decreasing; hence `[NeZero m]` is made explicit in the positivity,
  monotonicity, and error theorems.
- In `` and ``, when comparing directly against `cfc (fun μ ↦ (f μ)⁻¹) A φ`,
  the hypotheses `f μ ≠ 0` on `spectrum ℝ A` (and `0 < minEigenvalue A hA` in ``,
  whose role in the paper is stability of the shifted Cauchy problem `` yielding
  ``) are not needed for the norm inequality; the corresponding `norm_approx_*_sub_sol_le`
  theorems for solutions `u` of `cfc f A u = φ` explicitly assume `∀ μ ∈ spectrum ℝ A, f μ ≠ 0`.
- In `` and ``, continuity on `[0, T]` (`ContinuousOn w (Set.Icc 0 T)`) is
  made explicit alongside differentiability on `(0, T]` (`∀ t ∈ Set.Ioc 0 T, ...`) so that
  uniqueness holds up to `t = 0`.
- The line 267 display `(b_i (g_2 I + g_3 A)) + (I + g_1 A)) w_i` has an extra closing parenthesis
  after `g_3 A)` in the source `.tex`, formalized as
  `(b i • (g₂ • 1 + g₃ • A) + (1 + g₁ • A)) w = (g₂ • 1 + g₃ • A) φ`.
- Line 374 prints "is approximate solutions" (grammatical typo) for `wTilde`.
-/

@[expose] public section

open ContinuousLinearMap Filter InnerProductSpace NormedSpace Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2105_10432

section RationalApproximation

section RationalDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Scalar rational approximation function $r(\mu) = \sum_i a_i (b_i + \mu)^{-1}$. -/
noncomputable def rationalApproxFun {m : ℕ} (a b : Fin m → ℝ) (μ : ℝ) : ℝ :=
  ∑ i, a i * (b i + μ)⁻¹

/-- Definitional expansion of `Papers.arxiv_2105_10432.rationalApproxFun`. -/
theorem rationalApproxFun_def {m : ℕ} (a b : Fin m → ℝ) (μ : ℝ) :
    rationalApproxFun a b μ = ∑ i, a i * (b i + μ)⁻¹ :=
  rfl

/-- Rational approximation operator $r(A) = \sum_i a_i (b_i I + A)^{-1}$. -/
noncomputable def rationalApproxOp {m : ℕ} (a b : Fin m → ℝ) (A : H →L[ℝ] H) : H →L[ℝ] H :=
  ∑ i, a i • Ring.inverse (b i • (1 : H →L[ℝ] H) + A)

/-- Definitional expansion of `Papers.arxiv_2105_10432.rationalApproxOp`. -/
theorem rationalApproxOp_def {m : ℕ} (a b : Fin m → ℝ) (A : H →L[ℝ] H) :
    rationalApproxOp a b A = ∑ i, a i • Ring.inverse (b i • (1 : H →L[ℝ] H) + A) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2105_10432.rationalApproxOp`. -/
@[simp, grind =]
theorem rationalApproxOp_apply {m : ℕ} (a b : Fin m → ℝ) (A : H →L[ℝ] H) (φ : H) :
    rationalApproxOp a b A φ = ∑ i, a i • Ring.inverse (b i • (1 : H →L[ℝ] H) + A) φ := by
  rw [rationalApproxOp_def, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply]

/-- Generalized auxiliary operator $g(A) = (I + g_1 A)(g_2 I + g_3 A)^{-1}$. -/
noncomputable def rationalAuxOp (g₁ g₂ g₃ : ℝ) (A : H →L[ℝ] H) : H →L[ℝ] H :=
  (1 + g₁ • A) * Ring.inverse (g₂ • (1 : H →L[ℝ] H) + g₃ • A)

/-- Definitional expansion of `Papers.arxiv_2105_10432.rationalAuxOp`. -/
theorem rationalAuxOp_def (g₁ g₂ g₃ : ℝ) (A : H →L[ℝ] H) :
    rationalAuxOp g₁ g₂ g₃ A = (1 + g₁ • A) * Ring.inverse (g₂ • (1 : H →L[ℝ] H) + g₃ • A) :=
  rfl

private lemma commute_smul_one_add_smul (g₁ g₂ g₃ : ℝ) (A : H →L[ℝ] H) :
    Commute (g₂ • (1 : H →L[ℝ] H) + g₃ • A) (1 + g₁ • A) := by
  have h1 : Commute (g₂ • (1 : H →L[ℝ] H)) (1 : H →L[ℝ] H) :=
    (Commute.one_left 1).smul_left g₂
  have h2 : Commute (g₂ • (1 : H →L[ℝ] H)) (g₁ • A) :=
    (Commute.one_left A).smul_left g₂ |>.smul_right g₁
  have h3 : Commute (g₃ • A) (1 : H →L[ℝ] H) :=
    (Commute.one_right A).smul_left g₃
  have h4 : Commute (g₃ • A) (g₁ • A) :=
    ((Commute.refl A).smul_left g₃).smul_right g₁
  exact (h1.add_right h2).add_left (h3.add_right h4)

/-- Left-multiplication identity `(g₂ • 1 + g₃ • A) * rationalAuxOp g₁ g₂ g₃ A = 1 + g₁ • A`
whenever `g₂ • 1 + g₃ • A` is a unit. -/
theorem smul_one_add_smul_mul_rationalAuxOp {g₁ g₂ g₃ : ℝ} {A : H →L[ℝ] H}
    (hunit : IsUnit (g₂ • (1 : H →L[ℝ] H) + g₃ • A)) :
    (g₂ • (1 : H →L[ℝ] H) + g₃ • A) * rationalAuxOp g₁ g₂ g₃ A = 1 + g₁ • A := by
  rw [rationalAuxOp_def, ← mul_assoc, (commute_smul_one_add_smul g₁ g₂ g₃ A).eq, mul_assoc,
    Ring.mul_inverse_cancel _ hunit, mul_one]

/-- When `b i + μ ≠ 0` for all `μ ∈ spectrum ℝ A`, solving `(b i • 1 + A) (w i) = φ` yields
`rationalApproxOp a b A φ = ∑ i, a i • w i`. -/
theorem rationalApproxOp_apply_eq_sum_of_spectrum {m : ℕ} (a : Fin m → ℝ) {b : Fin m → ℝ}
    {A : H →L[ℝ] H} (hb : ∀ i, ∀ μ ∈ spectrum ℝ A, b i + μ ≠ 0)
    {w : Fin m → H} {φ : H} (hw : ∀ i, (b i • (1 : H →L[ℝ] H) + A) (w i) = φ) :
    rationalApproxOp a b A φ = ∑ i, a i • w i := by
  rw [rationalApproxOp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (smul_one_add_apply_eq_iff_of_spectrum (hb i) (w i) φ).mp (hw i)]

/-- Generalized linear subproblem equivalence: when `g₂ • 1 + g₃ • A` is invertible, solving
`(c • (g₂ • 1 + g₃ • A) + (1 + g₁ • A)) w = (g₂ • 1 + g₃ • A) φ` is equivalent to solving
`(c • 1 + rationalAuxOp g₁ g₂ g₃ A) w = φ`. -/
theorem smul_add_rationalAuxOp_apply_eq_iff {g₁ g₂ g₃ c : ℝ} {A : H →L[ℝ] H}
    (hunit : IsUnit (g₂ • (1 : H →L[ℝ] H) + g₃ • A)) (w φ : H) :
    (c • (g₂ • (1 : H →L[ℝ] H) + g₃ • A) + (1 + g₁ • A)) w =
        (g₂ • (1 : H →L[ℝ] H) + g₃ • A) φ ↔
      (c • (1 : H →L[ℝ] H) + rationalAuxOp g₁ g₂ g₃ A) w = φ := by
  set D : H →L[ℝ] H := g₂ • (1 : H →L[ℝ] H) + g₃ • A
  have hmul : D * (c • (1 : H →L[ℝ] H) + rationalAuxOp g₁ g₂ g₃ A) =
      c • D + (1 + g₁ • A) := by
    rw [mul_add, mul_smul_comm, mul_one, smul_one_add_smul_mul_rationalAuxOp hunit]
  have hD : D ((c • (1 : H →L[ℝ] H) + rationalAuxOp g₁ g₂ g₃ A) w) =
      (c • D + (1 + g₁ • A)) w := by
    rw [← mul_apply_eq_comp, hmul]
  rw [← hD]
  constructor
  · intro h
    calc
      (c • (1 : H →L[ℝ] H) + rationalAuxOp g₁ g₂ g₃ A) w
          = (1 : H →L[ℝ] H) ((c • (1 : H →L[ℝ] H) + rationalAuxOp g₁ g₂ g₃ A) w) := rfl
      _ = (Ring.inverse D * D) ((c • (1 : H →L[ℝ] H) + rationalAuxOp g₁ g₂ g₃ A) w) := by
        rw [Ring.inverse_mul_cancel D hunit]
      _ = Ring.inverse D (D ((c • (1 : H →L[ℝ] H) + rationalAuxOp g₁ g₂ g₃ A) w)) := by
        rw [mul_apply_eq_comp]
      _ = Ring.inverse D (D φ) := by rw [h]
      _ = (Ring.inverse D * D) φ := by rw [← mul_apply_eq_comp]
      _ = φ := by rw [Ring.inverse_mul_cancel D hunit, one_apply_eq_self]
  · intro h
    rw [h]

end RationalDefs

section RationalSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Functional calculus identity `rationalApproxOp a b A = cfc (rationalApproxFun a b) A` for
self-adjoint `A` when `b i + μ ≠ 0` on `spectrum ℝ A`. -/
theorem rationalApproxOp_eq_cfc {m : ℕ} (a b : Fin m → ℝ) {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    (hb : ∀ i, ∀ μ ∈ spectrum ℝ A, b i + μ ≠ 0) :
    rationalApproxOp a b A = cfc (rationalApproxFun a b) A := by
  rw [rationalApproxOp_def]
  have hterm : ∀ i : Fin m,
      a i • Ring.inverse (b i • (1 : H →L[ℝ] H) + A) = cfc (fun μ ↦ a i * (b i + μ)⁻¹) A := by
    intro i
    rw [ringInverse_smul_one_add_of_spectrum hA (hb i),
      ← cfc_const_mul (a i) (fun μ ↦ (b i + μ)⁻¹) A ((A.finite_spectrum ℝ).continuousOn _)]
  simp_rw [hterm, ← cfc_sum_univ _ A (fun i ↦ (A.finite_spectrum ℝ).continuousOn _)]
  refine cfc_congr fun μ _ ↦ ?_
  simp [rationalApproxFun_def]

/-- Functional calculus identity `rationalApproxOp a b A = cfc (rationalApproxFun a b) A` under
`δ • 1 ≤ A` and `0 < b i + δ`. -/
theorem rationalApproxOp_eq_cfc_of_smul_one_le {m : ℕ} (a b : Fin m → ℝ) {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) {δ : ℝ} (hδA : δ • (1 : H →L[ℝ] H) ≤ A) (hb : ∀ i, 0 < b i + δ) :
    rationalApproxOp a b A = cfc (rationalApproxFun a b) A := by
  refine rationalApproxOp_eq_cfc a b hA fun i μ hμ ↦ ?_
  have hδμ : δ ≤ μ := (smul_one_le_iff_spectrum_subset_Ici hA).mp hδA hμ
  linarith [hb i]

/-- Functional calculus identity `rationalApproxOp a b A = cfc (rationalApproxFun a b) A` when
`0 < minEigenvalue A hA` and `0 < b i`. -/
theorem rationalApproxOp_eq_cfc_of_minEigenvalue_pos {m : ℕ} (a b : Fin m → ℝ) {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) [Nontrivial H] (hmin : 0 < minEigenvalue A hA) (hb : ∀ i, 0 < b i) :
    rationalApproxOp a b A = cfc (rationalApproxFun a b) A :=
  rationalApproxOp_eq_cfc_of_smul_one_le a b hA (minEigenvalue_smul_one_le A hA)
    fun i ↦ add_pos (hb i) hmin

/-- Self-adjointness of `rationalApproxOp a b A` when `A` is self-adjoint and `b i + μ ≠ 0` on
`spectrum ℝ A`. -/
theorem isSelfAdjoint_rationalApproxOp {m : ℕ} (a b : Fin m → ℝ) {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (hb : ∀ i, ∀ μ ∈ spectrum ℝ A, b i + μ ≠ 0) :
    IsSelfAdjoint (rationalApproxOp a b A) := by
  rw [rationalApproxOp_eq_cfc a b hA hb]
  exact cfc_predicate _ A

/-- Strict positivity of `rationalApproxOp a b A` under `[NeZero m]`, `0 < δ`, `δ • 1 ≤ A`,
`0 < a i`, and `0 < b i`. -/
theorem isStrictlyPositive_rationalApproxOp_of_smul_one_le {m : ℕ} [NeZero m]
    {a b : Fin m → ℝ} {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {δ : ℝ} (hδ : 0 < δ)
    (hδA : δ • (1 : H →L[ℝ] H) ≤ A) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    IsStrictlyPositive (rationalApproxOp a b A) := by
  rw [rationalApproxOp_eq_cfc_of_smul_one_le a b hA hδA fun i ↦ add_pos (hb i) hδ,
    cfc_isStrictlyPositive_iff_spectrum hA]
  intro μ hμ
  have hδμ : δ ≤ μ := (smul_one_le_iff_spectrum_subset_Ici hA).mp hδA hμ
  rw [rationalApproxFun_def]
  exact Finset.sum_pos
    (fun i _ ↦ mul_pos (ha i) (inv_pos.mpr (by linarith [hb i]))) Finset.univ_nonempty

/-- Strict positivity of `rationalApproxOp a b A` under `[NeZero m]`, `0 < minEigenvalue A hA`,
`0 < a i`, and `0 < b i`. -/
theorem isStrictlyPositive_rationalApproxOp {m : ℕ} [NeZero m] {a b : Fin m → ℝ}
    {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) [Nontrivial H] (hmin : 0 < minEigenvalue A hA)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    IsStrictlyPositive (rationalApproxOp a b A) :=
  isStrictlyPositive_rationalApproxOp_of_smul_one_le hA hmin (minEigenvalue_smul_one_le A hA) ha hb

/-- Commutation `rationalApproxOp a b A * A = A * (rationalApproxOp a b A).adjoint` for
self-adjoint `A` when `b i + μ ≠ 0` on `spectrum ℝ A`. -/
theorem rationalApproxOp_mul_self_adjoint {m : ℕ} (a b : Fin m → ℝ) {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (hb : ∀ i, ∀ μ ∈ spectrum ℝ A, b i + μ ≠ 0) :
    rationalApproxOp a b A * A = A * (rationalApproxOp a b A).adjoint := by
  rw [(isSelfAdjoint_rationalApproxOp a b hA hb).adjoint_eq, rationalApproxOp_eq_cfc a b hA hb]
  conv_lhs => arg 2; rw [← cfc_id' ℝ A]
  conv_rhs => arg 1; rw [← cfc_id' ℝ A]
  rw [← cfc_mul (rationalApproxFun a b) (fun μ : ℝ ↦ μ) A ((A.finite_spectrum ℝ).continuousOn _)
      continuousOn_id,
    ← cfc_mul (fun μ : ℝ ↦ μ) (rationalApproxFun a b) A continuousOn_id
      ((A.finite_spectrum ℝ).continuousOn _)]
  exact cfc_congr fun μ _ ↦ mul_comm _ _

/-- Strict antitonicity of `rationalApproxFun a b` on `(0, ∞)` when `[NeZero m]`, `0 < a i`,
and `0 < b i`. -/
theorem strictAntiOn_rationalApproxFun {m : ℕ} [NeZero m] {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    StrictAntiOn (rationalApproxFun a b) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [rationalApproxFun_def]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
  have hx' : 0 < b i + x := add_pos (hb i) hx
  have hy' : 0 < b i + y := add_pos (hb i) hy
  have hxy' : b i + x < b i + y := add_lt_add_right hxy (b i)
  exact mul_lt_mul_of_pos_left (inv_lt_inv₀ hy' hx' |>.mpr hxy') (ha i)

/-- Under `δ • 1 ≤ A` and `0 < b i + δ`, solving `(b i • 1 + A) (w i) = φ` gives
`rationalApproxOp a b A φ = ∑ i, a i • w i`. -/
theorem rationalApproxOp_apply_eq_sum_of_smul_one_le {m : ℕ} (a : Fin m → ℝ) {b : Fin m → ℝ}
    {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {δ : ℝ} (hδA : δ • (1 : H →L[ℝ] H) ≤ A)
    (hb : ∀ i, 0 < b i + δ) {w : Fin m → H} {φ : H}
    (hw : ∀ i, (b i • (1 : H →L[ℝ] H) + A) (w i) = φ) :
    rationalApproxOp a b A φ = ∑ i, a i • w i := by
  refine rationalApproxOp_apply_eq_sum_of_spectrum a (fun i μ hμ ↦ ?_) hw
  have hδμ : δ ≤ μ := (smul_one_le_iff_spectrum_subset_Ici hA).mp hδA hμ
  linarith [hb i]

/-- Under `0 < minEigenvalue A hA` and `0 < b i`, solving `(b i • 1 + A) (w i) = φ` gives
`rationalApproxOp a b A φ = ∑ i, a i • w i`. -/
theorem rationalApproxOp_apply_eq_sum {m : ℕ} (a : Fin m → ℝ) {b : Fin m → ℝ} {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) [Nontrivial H] (hmin : 0 < minEigenvalue A hA) (hb : ∀ i, 0 < b i)
    {w : Fin m → H} {φ : H} (hw : ∀ i, (b i • (1 : H →L[ℝ] H) + A) (w i) = φ) :
    rationalApproxOp a b A φ = ∑ i, a i • w i :=
  rationalApproxOp_apply_eq_sum_of_smul_one_le a hA (minEigenvalue_smul_one_le A hA)
    (fun i ↦ add_pos (hb i) hmin) hw

private lemma cfc_const_add_const_mul {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (c d : ℝ) :
    cfc (fun μ ↦ c + d * μ) A = c • (1 : H →L[ℝ] H) + d • A := by
  have hc : cfc (fun _ : ℝ ↦ c) A = c • (1 : H →L[ℝ] H) := by
    rw [cfc_const c A, Algebra.algebraMap_eq_smul_one]
  have hd : cfc (fun μ : ℝ ↦ d * μ) A = d • A := cfc_const_mul_id d A
  rw [← hc, ← hd, ← cfc_add (R := ℝ) (f := fun _ ↦ c) (g := fun μ : ℝ ↦ d * μ) (a := A)
    continuousOn_const (continuousOn_const.mul continuousOn_id)]

/-- Invertibility of `g₂ • 1 + g₃ • A` when `A` is self-adjoint and `g₂ + g₃ * μ ≠ 0` on
`spectrum ℝ A`. -/
theorem isUnit_smul_one_add_smul_of_spectrum {g₂ g₃ : ℝ} {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    (hg : ∀ μ ∈ spectrum ℝ A, g₂ + g₃ * μ ≠ 0) :
    IsUnit (g₂ • (1 : H →L[ℝ] H) + g₃ • A) := by
  rw [← cfc_const_add_const_mul hA g₂ g₃]
  exact (isUnit_cfc_iff (fun μ ↦ g₂ + g₃ * μ) A
    ((A.finite_spectrum ℝ).continuousOn _) hA).mpr hg

/-- Functional calculus identity for `rationalAuxOp g₁ g₂ g₃ A` when `A` is self-adjoint and
`g₂ + g₃ * μ ≠ 0` on `spectrum ℝ A`. -/
theorem rationalAuxOp_eq_cfc (g₁ : ℝ) {g₂ g₃ : ℝ} {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    (hg : ∀ μ ∈ spectrum ℝ A, g₂ + g₃ * μ ≠ 0) :
    rationalAuxOp g₁ g₂ g₃ A = cfc (fun μ ↦ (1 + g₁ * μ) * (g₂ + g₃ * μ)⁻¹) A := by
  have hnum : (1 : H →L[ℝ] H) + g₁ • A = cfc (fun μ ↦ 1 + g₁ * μ) A := by
    simpa [one_smul] using (cfc_const_add_const_mul hA 1 g₁).symm
  rw [rationalAuxOp_def, hnum, ← cfc_const_add_const_mul hA g₂ g₃, ringInverse_cfc_eq hA hg,
    ← cfc_mul (fun μ ↦ 1 + g₁ * μ) (fun μ ↦ (g₂ + g₃ * μ)⁻¹) A
      ((A.finite_spectrum ℝ).continuousOn _) ((A.finite_spectrum ℝ).continuousOn _)]

/-- Strict positivity of `rationalAuxOp g₁ g₂ g₃ A` for nonnegative self-adjoint `A` and
`0 < g₁`, `0 < g₂`, `0 < g₃`. -/
theorem isStrictlyPositive_rationalAuxOp_of_nonneg {g₁ g₂ g₃ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hg₃ : 0 < g₃) {A : H →L[ℝ] H} (hA : 0 ≤ A) :
    IsStrictlyPositive (rationalAuxOp g₁ g₂ g₃ A) := by
  have hsa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hspec : ∀ μ ∈ spectrum ℝ A, 0 ≤ μ := (cfc_nonneg_iff_spectrum hsa id).mp (by
    simpa [cfc_id' ℝ A] using hA)
  have hdenom : ∀ μ ∈ spectrum ℝ A, g₂ + g₃ * μ ≠ 0 := fun μ hμ ↦
    (add_pos_of_pos_of_nonneg hg₂ (mul_nonneg hg₃.le (hspec μ hμ))).ne'
  rw [rationalAuxOp_eq_cfc g₁ hsa hdenom, cfc_isStrictlyPositive_iff_spectrum hsa]
  intro μ hμ
  have hnum : 0 < 1 + g₁ * μ :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hg₁.le (hspec μ hμ))
  have hden : 0 < g₂ + g₃ * μ := add_pos_of_pos_of_nonneg hg₂ (mul_nonneg hg₃.le (hspec μ hμ))
  exact mul_pos hnum (inv_pos.mpr hden)

/-- Strict positivity of `rationalAuxOp g₁ g₂ g₃ A` when `0 < minEigenvalue A hA` and
`0 < g₁`, `0 < g₂`, `0 < g₃`. -/
theorem isStrictlyPositive_rationalAuxOp {g₁ g₂ g₃ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hg₃ : 0 < g₃) {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) [Nontrivial H]
    (hmin : 0 < minEigenvalue A hA) :
    IsStrictlyPositive (rationalAuxOp g₁ g₂ g₃ A) :=
  isStrictlyPositive_rationalAuxOp_of_nonneg hg₁ hg₂ hg₃
    (isStrictlyPositive_of_minEigenvalue_pos hA hmin).nonneg

/-- Generalized linear subproblem equivalence for `0 < minEigenvalue A hA`, `0 < g₂`, and
`0 < g₃`. -/
theorem smul_add_rationalAuxOp_apply_eq_iff_of_minEigenvalue {g₁ g₂ g₃ c : ℝ} (hg₂ : 0 < g₂)
    (hg₃ : 0 < g₃) {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) [Nontrivial H]
    (hmin : 0 < minEigenvalue A hA) (w φ : H) :
    (c • (g₂ • (1 : H →L[ℝ] H) + g₃ • A) + (1 + g₁ • A)) w =
        (g₂ • (1 : H →L[ℝ] H) + g₃ • A) φ ↔
      (c • (1 : H →L[ℝ] H) + rationalAuxOp g₁ g₂ g₃ A) w = φ := by
  refine smul_add_rationalAuxOp_apply_eq_iff ?_ w φ
  refine isUnit_smul_one_add_smul_of_spectrum hA fun μ hμ ↦ ?_
  have hμ_pos : 0 < μ := hmin.trans_le (spectrum_subset_Icc_min_max A hA hμ).1
  exact (add_pos hg₂ (mul_pos hg₃ hμ_pos)).ne'

/-- Generalized rational approximation evaluation: under `0 < minEigenvalue A hA`,
`0 < g₁, g₂, g₃`, and `0 < b i`, solving
`(b i • (g₂ • 1 + g₃ • A) + (1 + g₁ • A)) (w i) = (g₂ • 1 + g₃ • A) φ` yields
`rationalApproxOp a b (rationalAuxOp g₁ g₂ g₃ A) φ = ∑ i, a i • w i`. -/
theorem rationalApproxOp_rationalAuxOp_apply_eq_sum {m : ℕ} (a : Fin m → ℝ) {b : Fin m → ℝ}
    {g₁ g₂ g₃ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hg₃ : 0 < g₃) {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) [Nontrivial H] (hmin : 0 < minEigenvalue A hA)
    (hb : ∀ i, 0 < b i) {w : Fin m → H} {φ : H}
    (hw : ∀ i,
      (b i • (g₂ • (1 : H →L[ℝ] H) + g₃ • A) + (1 + g₁ • A)) (w i) =
        (g₂ • (1 : H →L[ℝ] H) + g₃ • A) φ) :
    rationalApproxOp a b (rationalAuxOp g₁ g₂ g₃ A) φ = ∑ i, a i • w i := by
  have hGsp : IsStrictlyPositive (rationalAuxOp g₁ g₂ g₃ A) :=
    isStrictlyPositive_rationalAuxOp hg₁ hg₂ hg₃ hA hmin
  refine rationalApproxOp_apply_eq_sum_of_spectrum a (fun i μ hμ ↦ ?_) fun i ↦ ?_
  · have hμ_pos : 0 < μ := hGsp.spectrum_pos hμ
    exact (add_pos (hb i) hμ_pos).ne'
  · exact (smul_add_rationalAuxOp_apply_eq_iff_of_minEigenvalue hg₂ hg₃ hA hmin (w i) φ).mp
      (hw i)

end RationalSpectral

end RationalApproximation

section RationalApproximationError

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [Nontrivial H]

/-- Subproblem perturbation bound (``–``): when `wTilde i` approximates the
exact subproblem solution `w i` of `(b i • 1 + A) (w i) = φ` to accuracy
`(ε₀ / (b i + minEigenvalue A hA)) * ‖φ‖`, the induced error relative to `rationalApproxOp a b A φ`
is bounded by `ε₀ * ((f (minEigenvalue A hA))⁻¹ + ε) * ‖φ‖`. -/
theorem norm_approx_rational_sub_rationalApproxOp_le {m : ℕ} [NeZero m] {a b : Fin m → ℝ}
    {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (hmin : 0 < minEigenvalue A hA)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {f : ℝ → ℝ} {ε ε₀ : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |rationalApproxFun a b μ - (f μ)⁻¹| ≤ ε)
    {w wTilde : Fin m → H} {φ : H} (hw : ∀ i, (b i • (1 : H →L[ℝ] H) + A) (w i) = φ)
    (hwTilde : ∀ i, ‖wTilde i - w i‖ ≤ (ε₀ / (b i + minEigenvalue A hA)) * ‖φ‖) :
    ‖(∑ i, a i • wTilde i) - rationalApproxOp a b A φ‖ ≤
      ε₀ * ((f (minEigenvalue A hA))⁻¹ + ε) * ‖φ‖ := by
  rw [rationalApproxOp_apply_eq_sum a hA hmin hb hw, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  by_cases hφ : φ = 0
  · have h0 : ∀ i : Fin m, wTilde i - w i = 0 := fun i ↦
      norm_le_zero_iff.mp (by simpa [hφ] using hwTilde i)
    simp [h0, hφ]
  · have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
    have h0_pos : 0 < b 0 + minEigenvalue A hA := add_pos (hb 0) hmin
    have hε₀ : 0 ≤ ε₀ := by
      by_contra hneg
      push Not at hneg
      have hlt : (ε₀ / (b 0 + minEigenvalue A hA)) * ‖φ‖ < 0 :=
        mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hneg h0_pos) hφ_pos
      linarith [norm_nonneg (wTilde 0 - w 0), hwTilde 0]
    have hδ_mem : minEigenvalue A hA ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA) :=
      Set.left_mem_Icc.mpr (minEigenvalue_le_maxEigenvalue A hA)
    have hδ_err : rationalApproxFun a b (minEigenvalue A hA) ≤ (f (minEigenvalue A hA))⁻¹ + ε := by
      linarith [(abs_le.mp (hε _ hδ_mem)).2]
    calc
      ‖∑ i, a i • (wTilde i - w i)‖
          ≤ ∑ i, ‖a i • (wTilde i - w i)‖ := norm_sum_le _ _
      _ = ∑ i, a i * ‖wTilde i - w i‖ := Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (ha i).le]
      _ ≤ ∑ i, a i * ((ε₀ / (b i + minEigenvalue A hA)) * ‖φ‖) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hwTilde i) (ha i).le
      _ = ε₀ * rationalApproxFun a b (minEigenvalue A hA) * ‖φ‖ := by
        rw [rationalApproxFun_def, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [div_eq_mul_inv]
        ring
      _ ≤ ε₀ * ((f (minEigenvalue A hA))⁻¹ + ε) * ‖φ‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_err hε₀) hφ_pos.le

/-- Total error estimate (`` / ``) for an approximate rational solution
`∑ i, a i • wTilde i` relative to `cfc (fun μ ↦ (f μ)⁻¹) A φ`. -/
theorem norm_approx_rational_sub_exact_le {m : ℕ} [NeZero m] {a b : Fin m → ℝ} {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (hmin : 0 < minEigenvalue A hA) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) {f : ℝ → ℝ} {ε ε₀ : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |rationalApproxFun a b μ - (f μ)⁻¹| ≤ ε)
    {w wTilde : Fin m → H} {φ : H} (hw : ∀ i, (b i • (1 : H →L[ℝ] H) + A) (w i) = φ)
    (hwTilde : ∀ i, ‖wTilde i - w i‖ ≤ (ε₀ / (b i + minEigenvalue A hA)) * ‖φ‖) :
    ‖(∑ i, a i • wTilde i) - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ ≤
      (ε + ε₀ * ((f (minEigenvalue A hA))⁻¹ + ε)) * ‖φ‖ := by
  have h1 := norm_approx_rational_sub_rationalApproxOp_le hA hmin ha hb hε hw hwTilde
  have h2 : ‖rationalApproxOp a b A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ ≤ ε * ‖φ‖ := by
    rw [rationalApproxOp_eq_cfc_of_minEigenvalue_pos a b hA hmin hb]
    exact norm_error_le_of_abs_bound hA hε φ
  calc
    ‖(∑ i, a i • wTilde i) - cfc (fun μ ↦ (f μ)⁻¹) A φ‖
        ≤ ‖(∑ i, a i • wTilde i) - rationalApproxOp a b A φ‖ +
          ‖rationalApproxOp a b A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε₀ * ((f (minEigenvalue A hA))⁻¹ + ε) * ‖φ‖ + ε * ‖φ‖ := add_le_add h1 h2
    _ = (ε + ε₀ * ((f (minEigenvalue A hA))⁻¹ + ε)) * ‖φ‖ := by ring

/-- Total error estimate (`` / ``) expressed directly against the exact
solution `u` of `cfc f A u = φ` when `f μ ≠ 0` on `spectrum ℝ A`. -/
theorem norm_approx_rational_sub_sol_le {m : ℕ} [NeZero m] {a b : Fin m → ℝ} {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (hmin : 0 < minEigenvalue A hA) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) {f : ℝ → ℝ} (hf : ∀ μ ∈ spectrum ℝ A, f μ ≠ 0) {ε ε₀ : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |rationalApproxFun a b μ - (f μ)⁻¹| ≤ ε)
    {w wTilde : Fin m → H} {u φ : H} (hu : cfc f A u = φ)
    (hw : ∀ i, (b i • (1 : H →L[ℝ] H) + A) (w i) = φ)
    (hwTilde : ∀ i, ‖wTilde i - w i‖ ≤ (ε₀ / (b i + minEigenvalue A hA)) * ‖φ‖) :
    ‖(∑ i, a i • wTilde i) - u‖ ≤
      (ε + ε₀ * ((f (minEigenvalue A hA))⁻¹ + ε)) * ‖φ‖ := by
  rw [(cfc_apply_eq_iff hA hf u φ).mp hu]
  exact norm_approx_rational_sub_exact_le hA hmin ha hb hε hw hwTilde

end RationalApproximationError

section ExponentialSums

section ExpSumDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Scalar exponential-sum approximation function $r(\mu) = \sum_i a_i \exp(-b_i \mu)$. -/
noncomputable def expSumFun {m : ℕ} (a b : Fin m → ℝ) (μ : ℝ) : ℝ :=
  ∑ i, a i * Real.exp (-(b i * μ))

/-- Definitional expansion of `Papers.arxiv_2105_10432.expSumFun`. -/
theorem expSumFun_def {m : ℕ} (a b : Fin m → ℝ) (μ : ℝ) :
    expSumFun a b μ = ∑ i, a i * Real.exp (-(b i * μ)) :=
  rfl

/-- Exponential-sum approximation operator $r(A) = \sum_i a_i \exp(-b_i A)$. -/
noncomputable def expSumOp {m : ℕ} (a b : Fin m → ℝ) (A : H →L[ℝ] H) : H →L[ℝ] H :=
  ∑ i, a i • NormedSpace.exp (-(b i • A))

/-- Definitional expansion of `Papers.arxiv_2105_10432.expSumOp`. -/
theorem expSumOp_def {m : ℕ} (a b : Fin m → ℝ) (A : H →L[ℝ] H) :
    expSumOp a b A = ∑ i, a i • NormedSpace.exp (-(b i • A)) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2105_10432.expSumOp`. -/
@[simp, grind =]
theorem expSumOp_apply {m : ℕ} (a b : Fin m → ℝ) (A : H →L[ℝ] H) (φ : H) :
    expSumOp a b A φ = ∑ i, a i • NormedSpace.exp (-(b i • A)) φ := by
  rw [expSumOp_def, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply]

/-- Strict antitonicity of `expSumFun a b` on all of `ℝ` when `[NeZero m]`, `0 < a i`, and
`0 < b i`. -/
theorem strictAnti_expSumFun {m : ℕ} [NeZero m] {a b : Fin m → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) :
    StrictAnti (expSumFun a b) := by
  intro x y hxy
  simp only [expSumFun_def]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
  have hlt : -(b i * y) < -(b i * x) := neg_lt_neg (mul_lt_mul_of_pos_left hxy (hb i))
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlt) (ha i)

/-- Strict antitonicity of `expSumFun a b` on `(0, ∞)` when `[NeZero m]`, `0 < a i`, and
`0 < b i`. -/
theorem strictAntiOn_expSumFun {m : ℕ} [NeZero m] {a b : Fin m → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) :
    StrictAntiOn (expSumFun a b) (Set.Ioi 0) :=
  (strictAnti_expSumFun ha hb).strictAntiOn (Set.Ioi 0)

end ExpSumDefs

section ExpSumSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Functional calculus identity `expSumOp a b A = cfc (expSumFun a b) A` for self-adjoint `A`. -/
theorem expSumOp_eq_cfc {m : ℕ} (a b : Fin m → ℝ) {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) :
    expSumOp a b A = cfc (expSumFun a b) A := by
  rw [expSumOp_def]
  have hterm : ∀ i : Fin m,
      a i • NormedSpace.exp (-(b i • A)) = cfc (fun μ ↦ a i * Real.exp (-(b i * μ))) A := by
    intro i
    rw [← neg_smul, exp_smul_eq_cfc hA (-b i),
      ← cfc_const_mul (a i) (fun μ ↦ Real.exp (-b i * μ)) A
        ((A.finite_spectrum ℝ).continuousOn _)]
    exact cfc_congr fun μ _ ↦ by rw [neg_mul]
  simp_rw [hterm, ← cfc_sum_univ _ A (fun i ↦ (A.finite_spectrum ℝ).continuousOn _)]
  refine cfc_congr fun μ _ ↦ ?_
  simp [expSumFun_def]

/-- Self-adjointness of `expSumOp a b A` when `A` is self-adjoint. -/
theorem isSelfAdjoint_expSumOp {m : ℕ} (a b : Fin m → ℝ) {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (expSumOp a b A) := by
  rw [expSumOp_eq_cfc a b hA]
  exact cfc_predicate _ A

/-- Strict positivity of `expSumOp a b A` when `[NeZero m]`, `0 < a i`, and `A` is
self-adjoint. -/
theorem isStrictlyPositive_expSumOp {m : ℕ} [NeZero m] {a : Fin m → ℝ} (ha : ∀ i, 0 < a i)
    (b : Fin m → ℝ) {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) :
    IsStrictlyPositive (expSumOp a b A) := by
  rw [expSumOp_eq_cfc a b hA, cfc_isStrictlyPositive_iff_spectrum hA]
  intro μ _
  rw [expSumFun_def]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (ha i) (Real.exp_pos _)) Finset.univ_nonempty

/-- Commutation `expSumOp a b A * A = A * (expSumOp a b A).adjoint` for self-adjoint `A`. -/
theorem expSumOp_mul_self_adjoint {m : ℕ} (a b : Fin m → ℝ) {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) :
    expSumOp a b A * A = A * (expSumOp a b A).adjoint := by
  rw [(isSelfAdjoint_expSumOp a b hA).adjoint_eq, expSumOp_eq_cfc a b hA]
  conv_lhs => arg 2; rw [← cfc_id' ℝ A]
  conv_rhs => arg 1; rw [← cfc_id' ℝ A]
  rw [← cfc_mul (expSumFun a b) (fun μ : ℝ ↦ μ) A ((A.finite_spectrum ℝ).continuousOn _)
      continuousOn_id,
    ← cfc_mul (fun μ : ℝ ↦ μ) (expSumFun a b) A continuousOn_id
      ((A.finite_spectrum ℝ).continuousOn _)]
  exact cfc_congr fun μ _ ↦ mul_comm _ _

end ExpSumSpectral

section ExpSumODE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Existence for the linear Cauchy problem (``–``):
`t ↦ NormedSpace.exp (-(t • A)) φ` satisfies `dw/dt + A w = 0`. -/
theorem hasDerivAt_exp_neg_smul_apply (A : H →L[ℝ] H) (φ : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-(s • A)) φ)
      (-A (NormedSpace.exp (-(t • A)) φ)) t := by
  have h := (hasDerivAt_exp_smul_const' (-A) t).clm_apply (hasDerivAt_const t φ)
  simpa only [smul_neg, mul_apply_eq_comp, neg_apply, map_zero, add_zero] using h

/-- Uniqueness for the linear Cauchy problem (``–``): any function
continuous on `[0, T]` with `w 0 = φ` and `HasDerivAt w (-A (w t)) t` on `(0, T]` equals
`NormedSpace.exp (-(t • A)) φ` on `[0, T]`. -/
theorem eq_exp_neg_smul_apply_of_hasDerivAt {A : H →L[ℝ] H} {φ : H} {T : ℝ} {w : ℝ → H}
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) (hw_zero : w 0 = φ)
    (hw_deriv : ∀ t ∈ Set.Ioc 0 T, HasDerivAt w (-A (w t)) t) :
    ∀ t ∈ Set.Icc 0 T, w t = NormedSpace.exp (-(t • A)) φ := by
  let g : ℝ → H := fun t ↦ NormedSpace.exp (t • A) (w t)
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    (differentiable_exp_smul_const ℝ A).continuous.continuousOn.clm_apply hw_cont
  have hg_deriv : ∀ s ∈ Set.Ioc 0 T, HasDerivAt g 0 s := fun s hs ↦ by
    have h := (hasDerivAt_exp_smul_const A s).clm_apply (hw_deriv s hs)
    refine h.congr_deriv ?_
    rw [mul_apply_eq_comp, map_neg, add_neg_cancel]
  have hg_eq : ∀ t ∈ Set.Icc 0 T, g t = φ := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [g, hw_zero]
    · have hconst : ∀ ε ∈ Set.Ioo 0 t, g t = g ε := fun ε hε ↦ by
        refine constant_of_has_deriv_right_zero
          (hg_cont.mono (Set.Icc_subset_Icc hε.1.le ht.2)) (fun s hs ↦ ?_)
          t (Set.right_mem_Icc.mpr hε.2.le)
        exact (hg_deriv s ⟨hε.1.trans_le hs.1, hs.2.le.trans ht.2⟩).hasDerivWithinAt
      have hlim_const : Tendsto g (𝓝[>] 0) (𝓝 (g t)) :=
        tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht_pos) hconst)
      have hsub : Set.Ioo 0 t ⊆ Set.Icc 0 T := fun ε hε ↦ ⟨hε.1.le, hε.2.le.trans ht.2⟩
      have hlim_zero : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
        (hg_cont 0 ⟨le_rfl, ht_pos.le.trans ht.2⟩).tendsto.mono_left
          (nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsGT ht_pos) hsub))
      have hgt0 : g t = g 0 := tendsto_nhds_unique hlim_const hlim_zero
      simpa [g, hw_zero] using hgt0
  intro t ht
  have hexp_inv : NormedSpace.exp (-(t • A)) * NormedSpace.exp (t • A) = 1 := by
    rw [← neg_smul, ← NormedSpace.exp_add_smul A (-t) t, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  calc
    w t = (1 : H →L[ℝ] H) (w t) := rfl
    _ = (NormedSpace.exp (-(t • A)) * NormedSpace.exp (t • A)) (w t) := by rw [hexp_inv]
    _ = NormedSpace.exp (-(t • A)) (g t) := by rw [mul_apply_eq_comp]
    _ = NormedSpace.exp (-(t • A)) φ := by rw [hg_eq t ht]

/-- Representation `expSumOp a b A φ = ∑ i, a i • w (b i)` via the Cauchy problem
(``–``). -/
theorem expSumOp_apply_eq_sum_of_hasDerivAt {m : ℕ} (a : Fin m → ℝ) {b : Fin m → ℝ}
    {A : H →L[ℝ] H} {φ : H} {T : ℝ} {w : ℝ → H} (hb : ∀ i, b i ∈ Set.Icc 0 T)
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) (hw_zero : w 0 = φ)
    (hw_deriv : ∀ t ∈ Set.Ioc 0 T, HasDerivAt w (-A (w t)) t) :
    expSumOp a b A φ = ∑ i, a i • w (b i) := by
  rw [expSumOp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eq_exp_neg_smul_apply_of_hasDerivAt hw_cont hw_zero hw_deriv (b i) (hb i)]

/-- Generalized ES ODE (``): when `g₂ • 1 + g₃ • A` is invertible,
`w t = NormedSpace.exp (-(t • rationalAuxOp g₁ g₂ g₃ A)) φ` satisfies
`(g₂ • 1 + g₃ • A) (deriv w t) + (1 + g₁ • A) (w t) = 0`. -/
theorem deriv_exp_neg_smul_rationalAuxOp_eq {g₁ g₂ g₃ : ℝ} {A : H →L[ℝ] H}
    (hunit : IsUnit (g₂ • (1 : H →L[ℝ] H) + g₃ • A)) (φ : H) (t : ℝ) :
    (g₂ • (1 : H →L[ℝ] H) + g₃ • A)
        (deriv (fun s : ℝ ↦ NormedSpace.exp (-(s • rationalAuxOp g₁ g₂ g₃ A)) φ) t) +
        (1 + g₁ • A) (NormedSpace.exp (-(t • rationalAuxOp g₁ g₂ g₃ A)) φ) = 0 := by
  rw [(hasDerivAt_exp_neg_smul_apply (rationalAuxOp g₁ g₂ g₃ A) φ t).deriv, map_neg,
    ← mul_apply_eq_comp, smul_one_add_smul_mul_rationalAuxOp hunit, neg_add_cancel]

/-- Uniqueness for the generalized ES ODE (``): when `g₂ • 1 + g₃ • A` is invertible,
any solution `w` continuous on `[0, T]` with `w 0 = φ` and
`(g₂ • 1 + g₃ • A) w' + (1 + g₁ • A) (w t) = 0` on `(0, T]` equals
`NormedSpace.exp (-(t • rationalAuxOp g₁ g₂ g₃ A)) φ` on `[0, T]`. -/
theorem eq_exp_neg_smul_rationalAuxOp_apply_of_hasDerivAt {g₁ g₂ g₃ : ℝ} {A : H →L[ℝ] H}
    (hunit : IsUnit (g₂ • (1 : H →L[ℝ] H) + g₃ • A)) {φ : H} {T : ℝ} {w : ℝ → H}
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) (hw_zero : w 0 = φ)
    (hw_deriv : ∀ t ∈ Set.Ioc 0 T,
      ∃ w', HasDerivAt w w' t ∧
        (g₂ • (1 : H →L[ℝ] H) + g₃ • A) w' + (1 + g₁ • A) (w t) = 0) :
    ∀ t ∈ Set.Icc 0 T, w t = NormedSpace.exp (-(t • rationalAuxOp g₁ g₂ g₃ A)) φ := by
  refine eq_exp_neg_smul_apply_of_hasDerivAt hw_cont hw_zero fun t ht ↦ ?_
  obtain ⟨w', hw', heq⟩ := hw_deriv t ht
  have hinj : Function.Injective (g₂ • (1 : H →L[ℝ] H) + g₃ • A) :=
    (isUnit_iff_bijective.mp hunit).injective
  have hmatch : (g₂ • (1 : H →L[ℝ] H) + g₃ • A) w' =
      (g₂ • (1 : H →L[ℝ] H) + g₃ • A) (-rationalAuxOp g₁ g₂ g₃ A (w t)) := by
    rw [map_neg, ← mul_apply_eq_comp, smul_one_add_smul_mul_rationalAuxOp hunit]
    exact eq_neg_of_add_eq_zero_left heq
  rwa [hinj hmatch] at hw'

/-- Generalized ES representation (``): when `g₂ • 1 + g₃ • A` is invertible and `w`
solves `(g₂ • 1 + g₃ • A) w' + (1 + g₁ • A) (w t) = 0` on `(0, T]` with `w 0 = φ`,
`expSumOp a b (rationalAuxOp g₁ g₂ g₃ A) φ = ∑ i, a i • w (b i)`. -/
theorem expSumOp_rationalAuxOp_apply_eq_sum_of_hasDerivAt {m : ℕ} (a : Fin m → ℝ)
    {b : Fin m → ℝ} {g₁ g₂ g₃ : ℝ} {A : H →L[ℝ] H}
    (hunit : IsUnit (g₂ • (1 : H →L[ℝ] H) + g₃ • A)) {φ : H} {T : ℝ} {w : ℝ → H}
    (hb : ∀ i, b i ∈ Set.Icc 0 T) (hw_cont : ContinuousOn w (Set.Icc 0 T)) (hw_zero : w 0 = φ)
    (hw_deriv : ∀ t ∈ Set.Ioc 0 T,
      ∃ w', HasDerivAt w w' t ∧
        (g₂ • (1 : H →L[ℝ] H) + g₃ • A) w' + (1 + g₁ • A) (w t) = 0) :
    expSumOp a b (rationalAuxOp g₁ g₂ g₃ A) φ = ∑ i, a i • w (b i) := by
  rw [expSumOp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eq_exp_neg_smul_rationalAuxOp_apply_of_hasDerivAt hunit hw_cont hw_zero hw_deriv (b i)
    (hb i)]

/-- Shifted identity (``–``): for any `δ : ℝ`,
`expSumOp a b A = ∑ i, (a i * Real.exp (-(b i * δ))) • NormedSpace.exp (-(b i • (A - δ • 1)))`. -/
theorem expSumOp_eq_shifted {m : ℕ} (a b : Fin m → ℝ) (A : H →L[ℝ] H) (δ : ℝ) :
    expSumOp a b A =
      ∑ i, (a i * Real.exp (-(b i * δ))) •
        NormedSpace.exp (-(b i • (A - δ • (1 : H →L[ℝ] H)))) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ (H →L[ℝ] H)
  rw [expSumOp_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomm : Commute ((-(b i * δ)) • (1 : H →L[ℝ] H)) (-(b i • (A - δ • (1 : H →L[ℝ] H)))) :=
    (Commute.one_left _).smul_left _
  have hsplit : -(b i • A) =
      (-(b i * δ)) • (1 : H →L[ℝ] H) + -(b i • (A - δ • (1 : H →L[ℝ] H))) := by
    rw [smul_sub, smul_smul, neg_sub]
    module
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_real_smul_one,
    smul_mul_assoc, one_mul, smul_smul]

/-- Existence for the shifted Cauchy problem (``):
`t ↦ NormedSpace.exp (-(t • (A - δ • 1))) φ` satisfies `dw/dt + (A - δ I) w = 0`. -/
theorem hasDerivAt_exp_neg_smul_sub_smul_one_apply (A : H →L[ℝ] H) (δ : ℝ) (φ : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-(s • (A - δ • (1 : H →L[ℝ] H)))) φ)
      (-((A - δ • (1 : H →L[ℝ] H))
        (NormedSpace.exp (-(t • (A - δ • (1 : H →L[ℝ] H)))) φ))) t :=
  hasDerivAt_exp_neg_smul_apply (A - δ • (1 : H →L[ℝ] H)) φ t

/-- Shifted representation (``–``): if `w` solves the shifted Cauchy problem
`dw/dt + (A - δ I) w = 0`, `w 0 = φ` on `[0, T]` and `b i ∈ [0, T]`, then
`expSumOp a b A φ = ∑ i, (a i * Real.exp (-(b i * δ))) • w (b i)`. -/
theorem expSumOp_apply_eq_shifted_sum_of_hasDerivAt {m : ℕ} (a : Fin m → ℝ) {b : Fin m → ℝ}
    {A : H →L[ℝ] H} (δ : ℝ) {φ : H} {T : ℝ} {w : ℝ → H} (hb : ∀ i, b i ∈ Set.Icc 0 T)
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) (hw_zero : w 0 = φ)
    (hw_deriv : ∀ t ∈ Set.Ioc 0 T,
      HasDerivAt w (-((A - δ • (1 : H →L[ℝ] H)) (w t))) t) :
    expSumOp a b A φ = ∑ i, (a i * Real.exp (-(b i * δ))) • w (b i) := by
  rw [expSumOp_eq_shifted a b A δ, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, eq_exp_neg_smul_apply_of_hasDerivAt hw_cont hw_zero hw_deriv (b i) (hb i)]

end ExpSumODE

end ExponentialSums

section ExponentialSumError

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [Nontrivial H]

/-- Intermediate shifted ES subproblem perturbation bound (``–``, `apprOper.tex`
line 366): for `δ := minEigenvalue A hA`, `T := Finset.univ.sup' Finset.univ_nonempty b`, any exact
solution `w` of ``, ``, and approximate solution `wTilde` satisfying
`‖wTilde t - w t‖ ≤ ε₀ * ‖φ‖` on `(0, T]`, the perturbation relative to `expSumOp a b A φ` is
bounded by `ε₀ * expSumFun a b (minEigenvalue A hA) * ‖φ‖`. -/
theorem norm_approx_expSum_sub_expSumOp_le_expSumFun {m : ℕ} [NeZero m] {a b : Fin m → ℝ}
    {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {ε₀ : ℝ}
    {w wTilde : ℝ → H} {φ : H}
    (hw_cont : ContinuousOn w (Set.Icc 0 (Finset.univ.sup' Finset.univ_nonempty b)))
    (hw_zero : w 0 = φ)
    (hw_deriv : ∀ t ∈ Set.Ioc 0 (Finset.univ.sup' Finset.univ_nonempty b),
      HasDerivAt w (-((A - (minEigenvalue A hA) • (1 : H →L[ℝ] H)) (w t))) t)
    (hwTilde : ∀ t ∈ Set.Ioc 0 (Finset.univ.sup' Finset.univ_nonempty b),
      ‖wTilde t - w t‖ ≤ ε₀ * ‖φ‖) :
    ‖(∑ i, (a i * Real.exp (-(b i * minEigenvalue A hA))) • wTilde (b i)) -
        expSumOp a b A φ‖ ≤
      ε₀ * expSumFun a b (minEigenvalue A hA) * ‖φ‖ := by
  have hb_Ioc : ∀ i : Fin m,
      b i ∈ Set.Ioc 0 (Finset.univ.sup' Finset.univ_nonempty b) := fun i ↦
    ⟨hb i, Finset.le_sup' b (Finset.mem_univ i)⟩
  have hb_Icc : ∀ i : Fin m,
      b i ∈ Set.Icc 0 (Finset.univ.sup' Finset.univ_nonempty b) := fun i ↦
    Set.Ioc_subset_Icc_self (hb_Ioc i)
  rw [expSumOp_apply_eq_shifted_sum_of_hasDerivAt a (minEigenvalue A hA) hb_Icc hw_cont hw_zero
    hw_deriv, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc
    ‖∑ i, (a i * Real.exp (-(b i * minEigenvalue A hA))) • (wTilde (b i) - w (b i))‖
        ≤ ∑ i, ‖(a i * Real.exp (-(b i * minEigenvalue A hA))) • (wTilde (b i) - w (b i))‖ :=
      norm_sum_le _ _
    _ = ∑ i, (a i * Real.exp (-(b i * minEigenvalue A hA))) * ‖wTilde (b i) - w (b i)‖ :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (mul_pos (ha i) (Real.exp_pos _)).le]
    _ ≤ ∑ i, (a i * Real.exp (-(b i * minEigenvalue A hA))) * (ε₀ * ‖φ‖) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hwTilde (b i) (hb_Ioc i))
          (mul_pos (ha i) (Real.exp_pos _)).le
    _ = ε₀ * expSumFun a b (minEigenvalue A hA) * ‖φ‖ := by
      rw [expSumFun_def, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Shifted ES subproblem perturbation bound (``–``): for
`δ := minEigenvalue A hA`, `T := Finset.univ.sup' Finset.univ_nonempty b`, any exact solution `w`
of ``, ``, and approximate solution `wTilde` satisfying
`‖wTilde t - w t‖ ≤ ε₀ * ‖φ‖` on `(0, T]`, the perturbation relative to `expSumOp a b A φ` is
bounded by `ε₀ * ((f δ)⁻¹ + ε) * ‖φ‖`. -/
theorem norm_approx_expSum_sub_expSumOp_le {m : ℕ} [NeZero m] {a b : Fin m → ℝ}
    {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {f : ℝ → ℝ} {ε ε₀ : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |expSumFun a b μ - (f μ)⁻¹| ≤ ε)
    {w wTilde : ℝ → H} {φ : H}
    (hw_cont : ContinuousOn w (Set.Icc 0 (Finset.univ.sup' Finset.univ_nonempty b)))
    (hw_zero : w 0 = φ)
    (hw_deriv : ∀ t ∈ Set.Ioc 0 (Finset.univ.sup' Finset.univ_nonempty b),
      HasDerivAt w (-((A - (minEigenvalue A hA) • (1 : H →L[ℝ] H)) (w t))) t)
    (hwTilde : ∀ t ∈ Set.Ioc 0 (Finset.univ.sup' Finset.univ_nonempty b),
      ‖wTilde t - w t‖ ≤ ε₀ * ‖φ‖) :
    ‖(∑ i, (a i * Real.exp (-(b i * minEigenvalue A hA))) • wTilde (b i)) -
        expSumOp a b A φ‖ ≤
      ε₀ * ((f (minEigenvalue A hA))⁻¹ + ε) * ‖φ‖ := by
  refine (norm_approx_expSum_sub_expSumOp_le_expSumFun hA ha hb hw_cont hw_zero hw_deriv
    hwTilde).trans ?_
  by_cases hφ : φ = 0
  · simp [hφ]
  · have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
    have hb_Ioc : b 0 ∈ Set.Ioc 0 (Finset.univ.sup' Finset.univ_nonempty b) :=
      ⟨hb 0, Finset.le_sup' b (Finset.mem_univ 0)⟩
    have hε₀ : 0 ≤ ε₀ := by
      by_contra hneg
      push Not at hneg
      have hlt : ε₀ * ‖φ‖ < 0 := mul_neg_of_neg_of_pos hneg hφ_pos
      linarith [norm_nonneg (wTilde (b 0) - w (b 0)), hwTilde (b 0) hb_Ioc]
    have hδ_mem : minEigenvalue A hA ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA) :=
      Set.left_mem_Icc.mpr (minEigenvalue_le_maxEigenvalue A hA)
    have hδ_err : expSumFun a b (minEigenvalue A hA) ≤ (f (minEigenvalue A hA))⁻¹ + ε := by
      linarith [(abs_le.mp (hε _ hδ_mem)).2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_err hε₀) hφ_pos.le

/-- Total error estimate (`` / ``) for an approximate ES solution relative to
`cfc (fun μ ↦ (f μ)⁻¹) A φ`. -/
theorem norm_approx_expSum_sub_exact_le {m : ℕ} [NeZero m] {a b : Fin m → ℝ} {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {f : ℝ → ℝ} {ε ε₀ : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |expSumFun a b μ - (f μ)⁻¹| ≤ ε)
    {w wTilde : ℝ → H} {φ : H}
    (hw_cont : ContinuousOn w (Set.Icc 0 (Finset.univ.sup' Finset.univ_nonempty b)))
    (hw_zero : w 0 = φ)
    (hw_deriv : ∀ t ∈ Set.Ioc 0 (Finset.univ.sup' Finset.univ_nonempty b),
      HasDerivAt w (-((A - (minEigenvalue A hA) • (1 : H →L[ℝ] H)) (w t))) t)
    (hwTilde : ∀ t ∈ Set.Ioc 0 (Finset.univ.sup' Finset.univ_nonempty b),
      ‖wTilde t - w t‖ ≤ ε₀ * ‖φ‖) :
    ‖(∑ i, (a i * Real.exp (-(b i * minEigenvalue A hA))) • wTilde (b i)) -
        cfc (fun μ ↦ (f μ)⁻¹) A φ‖ ≤
      (ε + ε₀ * ((f (minEigenvalue A hA))⁻¹ + ε)) * ‖φ‖ := by
  have h1 := norm_approx_expSum_sub_expSumOp_le hA ha hb hε hw_cont hw_zero hw_deriv hwTilde
  have h2 : ‖expSumOp a b A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ ≤ ε * ‖φ‖ := by
    rw [expSumOp_eq_cfc a b hA]
    exact norm_error_le_of_abs_bound hA hε φ
  calc
    ‖(∑ i, (a i * Real.exp (-(b i * minEigenvalue A hA))) • wTilde (b i)) -
        cfc (fun μ ↦ (f μ)⁻¹) A φ‖
        ≤ ‖(∑ i, (a i * Real.exp (-(b i * minEigenvalue A hA))) • wTilde (b i)) -
            expSumOp a b A φ‖ +
          ‖expSumOp a b A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε₀ * ((f (minEigenvalue A hA))⁻¹ + ε) * ‖φ‖ + ε * ‖φ‖ := add_le_add h1 h2
    _ = (ε + ε₀ * ((f (minEigenvalue A hA))⁻¹ + ε)) * ‖φ‖ := by ring

/-- Total error estimate (`` / ``) expressed directly against the exact
solution `u` of `cfc f A u = φ` when `f μ ≠ 0` on `spectrum ℝ A`. -/
theorem norm_approx_expSum_sub_sol_le {m : ℕ} [NeZero m] {a b : Fin m → ℝ} {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {f : ℝ → ℝ}
    (hf : ∀ μ ∈ spectrum ℝ A, f μ ≠ 0) {ε ε₀ : ℝ}
    (hε : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |expSumFun a b μ - (f μ)⁻¹| ≤ ε)
    {w wTilde : ℝ → H} {u φ : H} (hu : cfc f A u = φ)
    (hw_cont : ContinuousOn w (Set.Icc 0 (Finset.univ.sup' Finset.univ_nonempty b)))
    (hw_zero : w 0 = φ)
    (hw_deriv : ∀ t ∈ Set.Ioc 0 (Finset.univ.sup' Finset.univ_nonempty b),
      HasDerivAt w (-((A - (minEigenvalue A hA) • (1 : H →L[ℝ] H)) (w t))) t)
    (hwTilde : ∀ t ∈ Set.Ioc 0 (Finset.univ.sup' Finset.univ_nonempty b),
      ‖wTilde t - w t‖ ≤ ε₀ * ‖φ‖) :
    ‖(∑ i, (a i * Real.exp (-(b i * minEigenvalue A hA))) • wTilde (b i)) - u‖ ≤
      (ε + ε₀ * ((f (minEigenvalue A hA))⁻¹ + ε)) * ‖φ‖ := by
  rw [(cfc_apply_eq_iff hA hf u φ).mp hu]
  exact norm_approx_expSum_sub_exact_le hA ha hb hε hw_cont hw_zero hw_deriv hwTilde

end ExponentialSumError

end Papers.arxiv_2105_10432

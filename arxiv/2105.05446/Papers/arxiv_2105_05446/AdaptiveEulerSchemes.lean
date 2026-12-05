module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samala Rathan, Deepit Shah, "Construction
   and comparative study of Euler method with adaptive IQ and IMQ-RBFs", arXiv:2105.05446,
   https://arxiv.org/abs/2105.05446, DOI: https://doi.org/10.1007/s40819-022-01423-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2105_05446.ImqRbfInterpolation
public import Papers.arxiv_2105_05446.IqRbfInterpolation
public import Papers.arxiv_2105_05446.RBFInterpolation

/-!
# IVP Mesh and One-Step Adaptive RBF Euler Schemes (`arXiv:2105.05446`)

This module formalizes the IVP and uniform-mesh setup, the classical forward Euler and one-step
adaptive IMQ/IQ/MQ/Gaussian RBF Euler schemes (plus their Taylor-approximated modified forms),
and the Section 2-to-3 interpolant-derivative bridges from Section 3 (``,
``, ``) and Table 1 (``) of Samala Rathan
and Deepit Shah, *Construction and comparative study of Euler method with adaptive IQ and IMQ-RBFs*
(`arXiv:2105.05446`, `Adaptive-Euler.tex`).

## Main declarations

* **IVP and uniform mesh (``)**:
  `Papers.arxiv_2105_05446.uniformGrid`, `Papers.arxiv_2105_05446.uniformGrid_zero`,
  `Papers.arxiv_2105_05446.uniformGrid_succ`, `Papers.arxiv_2105_05446.uniformGrid_self`,
  `Papers.arxiv_2105_05446.uniformGrid_mem_Icc`, `Papers.arxiv_2105_05446.IsIvpSolutionOn`,
  `Papers.arxiv_2105_05446.IsIvpSolutionOn.init_eq`,
  `Papers.arxiv_2105_05446.IsIvpSolutionOn.hasDerivWithinAt`,
  `Papers.arxiv_2105_05446.IsIvpSolutionOn.derivWithin_eq`,
  `Papers.arxiv_2105_05446.IsIvpSolutionOn.hasDerivAt_of_mem_Ioo`,
  `Papers.arxiv_2105_05446.IsIvpSolutionOn.deriv_eq_of_mem_Ioo`.
* **One-step Euler and RBF Euler schemes**:
  `Papers.arxiv_2105_05446.eulerNonautoStep`,
  `Papers.arxiv_2105_05446.eulerNonautoStep_autonomous_eq_forwardEulerStep`,
  `Papers.arxiv_2105_05446.imqEulerStep`, `Papers.arxiv_2105_05446.imqEulerStep_eq_add_sqrt`,
  `Papers.arxiv_2105_05446.imqTwoPointDeriv_imqEulerStep`,
  `Papers.arxiv_2105_05446.hasDerivAt_imqTwoPointInterpolant_imqEulerStep`,
  `Papers.arxiv_2105_05446.imqEulerStep_zero_param`,
  `Papers.arxiv_2105_05446.tendsto_imqEulerStep_zero`,
  `Papers.arxiv_2105_05446.modImqEulerStep`,
  `Papers.arxiv_2105_05446.modImqEulerStep_zero_param`,
  `Papers.arxiv_2105_05446.iqEulerStep`, `Papers.arxiv_2105_05446.iqEulerStep_eq_add`,
  `Papers.arxiv_2105_05446.iqTwoPointDeriv_iqEulerStep`,
  `Papers.arxiv_2105_05446.hasDerivAt_iqTwoPointInterpolant_iqEulerStep`,
  `Papers.arxiv_2105_05446.iqEulerStep_zero_param`,
  `Papers.arxiv_2105_05446.tendsto_iqEulerStep_zero`,
  `Papers.arxiv_2105_05446.modIqEulerStep`,
  `Papers.arxiv_2105_05446.modIqEulerStep_zero_param`,
  `Papers.arxiv_2105_05446.mqEulerStep`, `Papers.arxiv_2105_05446.mqEulerStep_zero_param`,
  `Papers.arxiv_2105_05446.gaussianEulerStep`,
  `Papers.arxiv_2105_05446.gaussianEulerStep_zero_param`.

## Source correspondence

`Adaptive-Euler.tex`:
* Section 3 (``, ``): `uniformGrid`, `IsIvpSolutionOn`,
  `IsIvpSolutionOn.derivWithin_eq`, `IsIvpSolutionOn.deriv_eq_of_mem_Ioo`.
* Section 3.1 (``):
  * ``, ``, ``: `imqEulerStep`,
    `imqEulerStep_eq_add_sqrt`, `imqTwoPointDeriv_imqEulerStep`,
    `hasDerivAt_imqTwoPointInterpolant_imqEulerStep`, `imqEulerStep_zero_param`,
    `tendsto_imqEulerStep_zero`.
  * ``: `modImqEulerStep`, `modImqEulerStep_zero_param`.
* Section 3.2 (``):
  * ``, ``, ``: `iqEulerStep`, `iqEulerStep_eq_add`,
    `iqTwoPointDeriv_iqEulerStep`, `hasDerivAt_iqTwoPointInterpolant_iqEulerStep`,
    `iqEulerStep_zero_param`, `tendsto_iqEulerStep_zero`.
  * Modified IQ scheme: `modIqEulerStep`, `modIqEulerStep_zero_param`.
* Table 1 (``): `eulerNonautoStep`, `mqEulerStep`, `gaussianEulerStep`,
  `imqEulerStep`, `iqEulerStep`.

## Formalization Notes

None (parameter-choice and backward-difference errata are documented in
`AdaptiveParametersAndRollouts.lean`).
-/

public section

namespace Papers.arxiv_2105_05446

open Filter
open scoped Topology

/-! ### 1. Initial Value Problem and Uniform Mesh (``) -/

/-- The $n$-th point $t_n = a + n (b - a) / N$ of the uniform mesh on $[a, b]$ with $N$
subintervals (``). -/
noncomputable def uniformGrid (a b : ℝ) (N n : ℕ) : ℝ :=
  a + (n : ℝ) * ((b - a) / (N : ℝ))

/-- Definitional unfolding of `uniformGrid`. -/
theorem uniformGrid_def (a b : ℝ) (N : ℕ) :
    uniformGrid a b N = fun (n : ℕ) ↦ a + (n : ℝ) * ((b - a) / (N : ℝ)) := by rfl

/-- Evaluation formula for `uniformGrid`. -/
@[simp, grind =]
theorem uniformGrid_apply (a b : ℝ) (N n : ℕ) :
    uniformGrid a b N n = a + (n : ℝ) * ((b - a) / (N : ℝ)) := by rfl

/-- The initial grid node $n = 0$ of `uniformGrid a b N` is $a$. -/
theorem uniformGrid_zero (a b : ℝ) (N : ℕ) : uniformGrid a b N 0 = a := by
  simp

/-- Recurrence relating consecutive nodes of `uniformGrid a b N`. -/
theorem uniformGrid_succ (a b : ℝ) (N n : ℕ) :
    uniformGrid a b N (n + 1) = uniformGrid a b N n + (b - a) / (N : ℝ) := by
  simp [Nat.cast_add, Nat.cast_one]
  ring

/-- When $N \ne 0$, the terminal grid node $n = N$ of `uniformGrid a b N` is $b$. -/
theorem uniformGrid_self (a b : ℝ) {N : ℕ} (hN : N ≠ 0) : uniformGrid a b N N = b := by
  have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [uniformGrid_apply]
  rw [mul_div_cancel₀ _ hN_real]
  ring

/-- Every grid node $t_n$ with $n \le N$ lies in $[a, b]$ whenever $a \le b$. -/
theorem uniformGrid_mem_Icc {a b : ℝ} (hab : a ≤ b) {N n : ℕ} (hn : n ≤ N) :
    uniformGrid a b N n ∈ Set.Icc a b := by
  rw [uniformGrid_apply, Set.mem_Icc]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.le_zero.mp hn, hab]
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hn_le : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn
    have hstep_nonneg : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hab) hN_pos.le
    refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) n], ?_⟩
    have hmul : (n : ℝ) * ((b - a) / (N : ℝ)) ≤ (N : ℝ) * ((b - a) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hn_le hstep_nonneg
    rw [mul_div_cancel₀ _ hN_pos.ne'] at hmul
    linarith

/-- Predicate asserting that $u : \mathbb{R} \to \mathbb{R}$ solves the initial value problem
$u'(t) = f(t, u(t))$ within $[a, b]$ with initial condition $u(a) = u_0$ (``). -/
def IsIvpSolutionOn (f : ℝ → ℝ → ℝ) (a b u₀ : ℝ) (u : ℝ → ℝ) : Prop :=
  u a = u₀ ∧ ∀ t ∈ Set.Icc a b, HasDerivWithinAt u (f t (u t)) (Set.Icc a b) t

/-- Definitional equality unfolding `IsIvpSolutionOn`. -/
theorem isIvpSolutionOn_def (f : ℝ → ℝ → ℝ) (a b u₀ : ℝ) (u : ℝ → ℝ) :
    IsIvpSolutionOn f a b u₀ u =
      (u a = u₀ ∧ ∀ t ∈ Set.Icc a b, HasDerivWithinAt u (f t (u t)) (Set.Icc a b) t) := by rfl

/-- Characterization of `IsIvpSolutionOn`. -/
@[simp, grind =]
theorem isIvpSolutionOn_iff {f : ℝ → ℝ → ℝ} {a b u₀ : ℝ} {u : ℝ → ℝ} :
    IsIvpSolutionOn f a b u₀ u ↔
      u a = u₀ ∧ ∀ t ∈ Set.Icc a b, HasDerivWithinAt u (f t (u t)) (Set.Icc a b) t := by
  exact Iff.rfl

/-- An IVP solution on $[a, b]$ satisfies the initial condition $u(a) = u_0$. -/
theorem IsIvpSolutionOn.init_eq {f : ℝ → ℝ → ℝ} {a b u₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsIvpSolutionOn f a b u₀ u) : u a = u₀ :=
  (isIvpSolutionOn_iff.mp hu).1

/-- An IVP solution on $[a, b]$ has derivative within $[a, b]$ equal to $f(t, u(t))$ at every
$t \in [a, b]$. -/
theorem IsIvpSolutionOn.hasDerivWithinAt {f : ℝ → ℝ → ℝ} {a b u₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsIvpSolutionOn f a b u₀ u) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt u (f t (u t)) (Set.Icc a b) t :=
  (isIvpSolutionOn_iff.mp hu).2 t ht

/-- On a nondegenerate interval $a < b$, `derivWithin u (Set.Icc a b) t = f t (u t)` for every
$t \in [a, b]$. -/
theorem IsIvpSolutionOn.derivWithin_eq {f : ℝ → ℝ → ℝ} {a b u₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsIvpSolutionOn f a b u₀ u) (hab : a < b) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    derivWithin u (Set.Icc a b) t = f t (u t) :=
  (hu.hasDerivWithinAt ht).derivWithin (uniqueDiffOn_Icc hab t ht)

/-- At any interior point $t \in (a, b)$, an IVP solution on $[a, b]$ satisfies
`HasDerivAt u (f t (u t)) t`. -/
theorem IsIvpSolutionOn.hasDerivAt_of_mem_Ioo {f : ℝ → ℝ → ℝ} {a b u₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsIvpSolutionOn f a b u₀ u) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasDerivAt u (f t (u t)) t :=
  (hu.hasDerivWithinAt (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- At any interior point $t \in (a, b)$, an IVP solution on $[a, b]$ satisfies
`deriv u t = f t (u t)`. -/
theorem IsIvpSolutionOn.deriv_eq_of_mem_Ioo {f : ℝ → ℝ → ℝ} {a b u₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsIvpSolutionOn f a b u₀ u) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    deriv u t = f t (u t) :=
  (hu.hasDerivAt_of_mem_Ioo ht).deriv

/-! ### 2. One-Step RBF Euler Schemes and Section 2-to-3 Bridges -/

/-- Classical non-autonomous forward Euler step $u_{n+1} = u_n + h f(t_n, u_n)$
(``). -/
noncomputable def eulerNonautoStep (f : ℝ → ℝ → ℝ) (h t u : ℝ) : ℝ :=
  u + h * f t u

/-- Definitional unfolding of `eulerNonautoStep`. -/
theorem eulerNonautoStep_def (f : ℝ → ℝ → ℝ) :
    eulerNonautoStep f = fun h t u ↦ u + h * f t u := by rfl

/-- Evaluation formula for `eulerNonautoStep`. -/
@[simp, grind =]
theorem eulerNonautoStep_apply (f : ℝ → ℝ → ℝ) (h t u : ℝ) :
    eulerNonautoStep f h t u = u + h * f t u := by rfl

/-- For an autonomous right-hand side `fun _ y ↦ v y`, `eulerNonautoStep` reduces to
`forwardEulerStep v`. -/
theorem eulerNonautoStep_autonomous_eq_forwardEulerStep (v : ℝ → ℝ) (h t u : ℝ) :
    eulerNonautoStep (fun _ y ↦ v y) h t u = forwardEulerStep v h u := by
  rw [eulerNonautoStep_apply, forwardEulerStep_apply, smul_eq_mul]

/-- One-step adaptive IMQ-RBF Euler update
$u_{n+1} = ((1 + \varepsilon_n^2 h^2) h f(t_n, u_n) + u_n) / \sqrt{1 + \varepsilon_n^2 h^2}$
(``, ``, ``). -/
noncomputable def imqEulerStep (f : ℝ → ℝ → ℝ) (epsSq h t u : ℝ) : ℝ :=
  ((1 + epsSq * h ^ 2) * h * f t u + u) / Real.sqrt (1 + epsSq * h ^ 2)

/-- Definitional unfolding of `imqEulerStep`. -/
theorem imqEulerStep_def (f : ℝ → ℝ → ℝ) :
    imqEulerStep f = fun epsSq h t u ↦
      ((1 + epsSq * h ^ 2) * h * f t u + u) / Real.sqrt (1 + epsSq * h ^ 2) := by rfl

/-- Evaluation formula for `imqEulerStep`. -/
@[simp, grind =]
theorem imqEulerStep_apply (f : ℝ → ℝ → ℝ) (epsSq h t u : ℝ) :
    imqEulerStep f epsSq h t u =
      ((1 + epsSq * h ^ 2) * h * f t u + u) / Real.sqrt (1 + epsSq * h ^ 2) := by rfl

/-- Equivalent split square-root form of `imqEulerStep` when $1 + \varepsilon^2 h^2 > 0$
(Section 4.1). -/
theorem imqEulerStep_eq_add_sqrt (f : ℝ → ℝ → ℝ) {epsSq h : ℝ} (hpos : 0 < 1 + epsSq * h ^ 2)
    (t u : ℝ) :
    imqEulerStep f epsSq h t u =
      Real.sqrt (1 + epsSq * h ^ 2) * h * f t u + u / Real.sqrt (1 + epsSq * h ^ 2) := by
  set y := 1 + epsSq * h ^ 2
  set s := Real.sqrt y
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : s ^ 2 = y := Real.sq_sqrt hpos.le
  rw [imqEulerStep_apply]
  change (y * h * f t u + u) / s = s * h * f t u + u / s
  field_simp [hs]
  rw [hsq]
  ring

/-- Section 2-to-3 bridge: for $h \ne 0$, the two-point IMQ-RBF interpolant derivative
`imqTwoPointDeriv` evaluated at $(u, \mathrm{imqEulerStep}\ f\ (\varepsilon^2)\ h\ t\ u)$ recovers
$f(t, u)$ (``). -/
theorem imqTwoPointDeriv_imqEulerStep (f : ℝ → ℝ → ℝ) (t u : ℝ) {h : ℝ} (hh : h ≠ 0) (ε : ℝ) :
    imqTwoPointDeriv u (imqEulerStep f (ε ^ 2) h t u) h ε = f t u := by
  rw [imqTwoPointDeriv_def, imqEulerStep_apply]
  set y := 1 + ε ^ 2 * h ^ 2
  set s := Real.sqrt y
  have hy : 0 < y := by positivity
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hsq : s ^ 2 = y := Real.sq_sqrt hy.le
  change ((y * h * f t u + u) / s * s - u) / (y * h) = f t u
  rw [div_mul_cancel₀ _ hs, add_sub_cancel_right]
  have hyh : y * h ≠ 0 := mul_ne_zero hy.ne' hh
  field_simp [hy.ne', hh, hyh]

/-- Section 2-to-3 interpolant bridge: for $\varepsilon \ne 0$ and $h \ne 0$, the two-point
IMQ-RBF interpolant through $(t, u)$ and
$(t + h, \mathrm{imqEulerStep}\ f\ (\varepsilon^2)\ h\ t\ u)$ interpolates those nodal values and
has derivative $f(t, u)$ at $t$ (``). -/
theorem hasDerivAt_imqTwoPointInterpolant_imqEulerStep (f : ℝ → ℝ → ℝ) (t u : ℝ)
    {h ε : ℝ} (hε : ε ≠ 0) (hh : h ≠ 0) :
    let u₁ := imqEulerStep f (ε ^ 2) h t u
    let lam := ![imqTwoPointLambda0 u u₁ h ε, imqTwoPointLambda1 u u₁ h ε]
    (rbfInterpolant imqPhi ![t, t + h] (fun _ ↦ ε) lam t = u ∧
      rbfInterpolant imqPhi ![t, t + h] (fun _ ↦ ε) lam (t + h) = u₁) ∧
      HasDerivAt (rbfInterpolant imqPhi ![t, t + h] (fun _ ↦ ε) lam) (f t u) t := by
  intro u₁ lam
  have hne : t + h ≠ t := by
    intro h0
    apply hh
    linarith
  have hsub : t + h - t = h := add_sub_cancel_left t h
  have hinterp := imqTwoPoint_interpolates hε hne u u₁
  have hderiv := hasDerivAt_imqTwoPointInterpolant_fst hε (hsub ▸ hh) u u₁
  rw [hsub] at hinterp hderiv
  rw [imqTwoPointDeriv_imqEulerStep f t u hh ε] at hderiv
  exact ⟨hinterp, hderiv⟩

/-- At `epsSq = 0`, `imqEulerStep` coincides with `eulerNonautoStep`. -/
theorem imqEulerStep_zero_param (f : ℝ → ℝ → ℝ) (h t u : ℝ) :
    imqEulerStep f 0 h t u = eulerNonautoStep f h t u := by
  simp [imqEulerStep_apply, eulerNonautoStep_apply, add_comm]

/-- As `epsSq → 0`, `imqEulerStep f epsSq h t u` converges to `eulerNonautoStep f h t u`. -/
theorem tendsto_imqEulerStep_zero (f : ℝ → ℝ → ℝ) (h t u : ℝ) :
    Tendsto (fun epsSq ↦ imqEulerStep f epsSq h t u) (𝓝 0)
      (𝓝 (eulerNonautoStep f h t u)) := by
  rw [← imqEulerStep_zero_param f h t u]
  have hfun : (fun epsSq ↦ imqEulerStep f epsSq h t u) =
      fun epsSq ↦ ((1 + epsSq * h ^ 2) * h * f t u + u) / Real.sqrt (1 + epsSq * h ^ 2) :=
    funext fun epsSq ↦ imqEulerStep_apply f epsSq h t u
  rw [hfun]
  have hcont : ContinuousAt
      (fun epsSq ↦ ((1 + epsSq * h ^ 2) * h * f t u + u) / Real.sqrt (1 + epsSq * h ^ 2)) 0 := by
    refine ContinuousAt.div (by fun_prop) ?_ (by simp)
    exact ContinuousAt.sqrt (by fun_prop)
  exact hcont.tendsto

/-- Taylor-approximated modified IMQ-RBF Euler step
$u_{n+1} = (1 - \varepsilon_n^2 h^2 / 2) ((1 + \varepsilon_n^2 h^2) h f(t_n, u_n) + u_n)$
(``). -/
noncomputable def modImqEulerStep (f : ℝ → ℝ → ℝ) (epsSq h t u : ℝ) : ℝ :=
  (1 - epsSq * h ^ 2 / 2) * ((1 + epsSq * h ^ 2) * h * f t u + u)

/-- Definitional unfolding of `modImqEulerStep`. -/
theorem modImqEulerStep_def (f : ℝ → ℝ → ℝ) :
    modImqEulerStep f = fun epsSq h t u ↦
      (1 - epsSq * h ^ 2 / 2) * ((1 + epsSq * h ^ 2) * h * f t u + u) := by rfl

/-- Evaluation formula for `modImqEulerStep`. -/
@[simp, grind =]
theorem modImqEulerStep_apply (f : ℝ → ℝ → ℝ) (epsSq h t u : ℝ) :
    modImqEulerStep f epsSq h t u =
      (1 - epsSq * h ^ 2 / 2) * ((1 + epsSq * h ^ 2) * h * f t u + u) := by rfl

/-- At `epsSq = 0`, `modImqEulerStep` coincides with `eulerNonautoStep`. -/
theorem modImqEulerStep_zero_param (f : ℝ → ℝ → ℝ) (h t u : ℝ) :
    modImqEulerStep f 0 h t u = eulerNonautoStep f h t u := by
  simp [modImqEulerStep_apply, eulerNonautoStep_apply, add_comm]

/-- One-step adaptive IQ-RBF Euler update
$u_{n+1} = (h (1 + \varepsilon_n^2 h^2)(2 + \varepsilon_n^2 h^2) f(t_n, u_n) + 2 u_n) /
(2 (1 + \varepsilon_n^2 h^2))$ (``, ``, ``). -/
noncomputable def iqEulerStep (f : ℝ → ℝ → ℝ) (epsSq h t u : ℝ) : ℝ :=
  (h * (1 + epsSq * h ^ 2) * (2 + epsSq * h ^ 2) * f t u + 2 * u) / (2 * (1 + epsSq * h ^ 2))

/-- Definitional unfolding of `iqEulerStep`. -/
theorem iqEulerStep_def (f : ℝ → ℝ → ℝ) :
    iqEulerStep f = fun epsSq h t u ↦
      (h * (1 + epsSq * h ^ 2) * (2 + epsSq * h ^ 2) * f t u + 2 * u) /
        (2 * (1 + epsSq * h ^ 2)) := by rfl

/-- Evaluation formula for `iqEulerStep`. -/
@[simp, grind =]
theorem iqEulerStep_apply (f : ℝ → ℝ → ℝ) (epsSq h t u : ℝ) :
    iqEulerStep f epsSq h t u =
      (h * (1 + epsSq * h ^ 2) * (2 + epsSq * h ^ 2) * f t u + 2 * u) /
        (2 * (1 + epsSq * h ^ 2)) := by rfl

/-- Equivalent split form of `iqEulerStep` when $1 + \varepsilon^2 h^2 \ne 0$ (Section 4.2). -/
theorem iqEulerStep_eq_add (f : ℝ → ℝ → ℝ) {epsSq h : ℝ} (hne : 1 + epsSq * h ^ 2 ≠ 0)
    (t u : ℝ) :
    iqEulerStep f epsSq h t u =
      (2 + epsSq * h ^ 2) * h * f t u / 2 + u / (1 + epsSq * h ^ 2) := by
  set y := 1 + epsSq * h ^ 2
  rw [iqEulerStep_apply]
  change (h * y * (2 + epsSq * h ^ 2) * f t u + 2 * u) / (2 * y) =
    (2 + epsSq * h ^ 2) * h * f t u / 2 + u / y
  field_simp [hne]

/-- Section 2-to-3 bridge: for $h \ne 0$, the two-point IQ-RBF interpolant derivative
`iqTwoPointDeriv` evaluated at $(u, \mathrm{iqEulerStep}\ f\ (\varepsilon^2)\ h\ t\ u)$ recovers
$f(t, u)$ (``). -/
theorem iqTwoPointDeriv_iqEulerStep (f : ℝ → ℝ → ℝ) (t u : ℝ) {h : ℝ} (hh : h ≠ 0) (ε : ℝ) :
    iqTwoPointDeriv u (iqEulerStep f (ε ^ 2) h t u) h ε = f t u := by
  rw [iqTwoPointDeriv_def, iqEulerStep_apply]
  have hy1 : 1 + ε ^ 2 * h ^ 2 ≠ 0 := by positivity
  have hy2 : 2 + ε ^ 2 * h ^ 2 ≠ 0 := by positivity
  field_simp [hh, hy1, hy2]
  ring

/-- Section 2-to-3 interpolant bridge: for $\varepsilon \ne 0$ and $h \ne 0$, the two-point IQ-RBF
interpolant through $(t, u)$ and
$(t + h, \mathrm{iqEulerStep}\ f\ (\varepsilon^2)\ h\ t\ u)$ interpolates those nodal values and
has derivative $f(t, u)$ at $t$ (``). -/
theorem hasDerivAt_iqTwoPointInterpolant_iqEulerStep (f : ℝ → ℝ → ℝ) (t u : ℝ)
    {h ε : ℝ} (hε : ε ≠ 0) (hh : h ≠ 0) :
    let u₁ := iqEulerStep f (ε ^ 2) h t u
    let lam := ![iqTwoPointLambda0 u u₁ h ε, iqTwoPointLambda1 u u₁ h ε]
    (rbfInterpolant iqPhi ![t, t + h] (fun _ ↦ ε) lam t = u ∧
      rbfInterpolant iqPhi ![t, t + h] (fun _ ↦ ε) lam (t + h) = u₁) ∧
      HasDerivAt (rbfInterpolant iqPhi ![t, t + h] (fun _ ↦ ε) lam) (f t u) t := by
  intro u₁ lam
  have hne : t + h ≠ t := by
    intro h0
    apply hh
    linarith
  have hsub : t + h - t = h := add_sub_cancel_left t h
  have hinterp := iqTwoPoint_interpolates hε hne u u₁
  have hderiv := hasDerivAt_iqTwoPointInterpolant_fst hε (hsub ▸ hh) u u₁
  rw [hsub] at hinterp hderiv
  rw [iqTwoPointDeriv_iqEulerStep f t u hh ε] at hderiv
  exact ⟨hinterp, hderiv⟩

/-- At `epsSq = 0`, `iqEulerStep` coincides with `eulerNonautoStep`. -/
theorem iqEulerStep_zero_param (f : ℝ → ℝ → ℝ) (h t u : ℝ) :
    iqEulerStep f 0 h t u = eulerNonautoStep f h t u := by
  rw [iqEulerStep_apply, eulerNonautoStep_apply]
  ring

/-- As `epsSq → 0`, `iqEulerStep f epsSq h t u` converges to `eulerNonautoStep f h t u`. -/
theorem tendsto_iqEulerStep_zero (f : ℝ → ℝ → ℝ) (h t u : ℝ) :
    Tendsto (fun epsSq ↦ iqEulerStep f epsSq h t u) (𝓝 0)
      (𝓝 (eulerNonautoStep f h t u)) := by
  rw [← iqEulerStep_zero_param f h t u]
  have hfun : (fun epsSq ↦ iqEulerStep f epsSq h t u) =
      fun epsSq ↦ (h * (1 + epsSq * h ^ 2) * (2 + epsSq * h ^ 2) * f t u + 2 * u) /
        (2 * (1 + epsSq * h ^ 2)) :=
    funext fun epsSq ↦ iqEulerStep_apply f epsSq h t u
  rw [hfun]
  have hcont : ContinuousAt
      (fun epsSq ↦ (h * (1 + epsSq * h ^ 2) * (2 + epsSq * h ^ 2) * f t u + 2 * u) /
        (2 * (1 + epsSq * h ^ 2))) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  exact hcont.tendsto

/-- Taylor-approximated modified IQ-RBF Euler step
$u_{n+1} = (1 - \varepsilon_n^2 h^2) (h (1 + \varepsilon_n^2 h^2)(2 + \varepsilon_n^2 h^2)
f(t_n, u_n) / 2 + u_n)$ (Section 3.2). -/
noncomputable def modIqEulerStep (f : ℝ → ℝ → ℝ) (epsSq h t u : ℝ) : ℝ :=
  (1 - epsSq * h ^ 2) * (h * (1 + epsSq * h ^ 2) * (2 + epsSq * h ^ 2) * f t u / 2 + u)

/-- Definitional unfolding of `modIqEulerStep`. -/
theorem modIqEulerStep_def (f : ℝ → ℝ → ℝ) :
    modIqEulerStep f = fun epsSq h t u ↦
      (1 - epsSq * h ^ 2) *
        (h * (1 + epsSq * h ^ 2) * (2 + epsSq * h ^ 2) * f t u / 2 + u) := by rfl

/-- Evaluation formula for `modIqEulerStep`. -/
@[simp, grind =]
theorem modIqEulerStep_apply (f : ℝ → ℝ → ℝ) (epsSq h t u : ℝ) :
    modIqEulerStep f epsSq h t u =
      (1 - epsSq * h ^ 2) *
        (h * (1 + epsSq * h ^ 2) * (2 + epsSq * h ^ 2) * f t u / 2 + u) := by rfl

/-- At `epsSq = 0`, `modIqEulerStep` coincides with `eulerNonautoStep`. -/
theorem modIqEulerStep_zero_param (f : ℝ → ℝ → ℝ) (h t u : ℝ) :
    modIqEulerStep f 0 h t u = eulerNonautoStep f h t u := by
  rw [modIqEulerStep_apply, eulerNonautoStep_apply]
  ring

/-- Adaptive MQ-RBF Euler step $u_{n+1} = (1 + \varepsilon_n^2 h^2 / 2)(u_n + h f(t_n, u_n))$
(``). -/
noncomputable def mqEulerStep (f : ℝ → ℝ → ℝ) (epsSq h t u : ℝ) : ℝ :=
  (1 + epsSq * h ^ 2 / 2) * (u + h * f t u)

/-- Definitional unfolding of `mqEulerStep`. -/
theorem mqEulerStep_def (f : ℝ → ℝ → ℝ) :
    mqEulerStep f = fun epsSq h t u ↦ (1 + epsSq * h ^ 2 / 2) * (u + h * f t u) := by rfl

/-- Evaluation formula for `mqEulerStep`. -/
@[simp, grind =]
theorem mqEulerStep_apply (f : ℝ → ℝ → ℝ) (epsSq h t u : ℝ) :
    mqEulerStep f epsSq h t u = (1 + epsSq * h ^ 2 / 2) * (u + h * f t u) := by rfl

/-- At `epsSq = 0`, `mqEulerStep` coincides with `eulerNonautoStep`. -/
theorem mqEulerStep_zero_param (f : ℝ → ℝ → ℝ) (h t u : ℝ) :
    mqEulerStep f 0 h t u = eulerNonautoStep f h t u := by
  simp [mqEulerStep_apply, eulerNonautoStep_apply]

/-- Adaptive Gaussian-RBF Euler step
$u_{n+1} = u_n \exp(-\varepsilon_n^2 h^2) + h f(t_n, u_n)$ (``). -/
noncomputable def gaussianEulerStep (f : ℝ → ℝ → ℝ) (epsSq h t u : ℝ) : ℝ :=
  u * Real.exp (-epsSq * h ^ 2) + h * f t u

/-- Definitional unfolding of `gaussianEulerStep`. -/
theorem gaussianEulerStep_def (f : ℝ → ℝ → ℝ) :
    gaussianEulerStep f = fun epsSq h t u ↦ u * Real.exp (-epsSq * h ^ 2) + h * f t u := by rfl

/-- Evaluation formula for `gaussianEulerStep`. -/
@[simp, grind =]
theorem gaussianEulerStep_apply (f : ℝ → ℝ → ℝ) (epsSq h t u : ℝ) :
    gaussianEulerStep f epsSq h t u = u * Real.exp (-epsSq * h ^ 2) + h * f t u := by rfl

/-- At `epsSq = 0`, `gaussianEulerStep` coincides with `eulerNonautoStep`. -/
theorem gaussianEulerStep_zero_param (f : ℝ → ℝ → ℝ) (h t u : ℝ) :
    gaussianEulerStep f 0 h t u = eulerNonautoStep f h t u := by
  simp [gaussianEulerStep_apply, eulerNonautoStep_apply]

/-! ### 3. Non-Vacuity and Concrete Sanity Checks -/

/-- Non-vacuity witness: the constant function $u(t) = 1$ solves $u' = 0$ on $[0, 1]$ with
$u(0) = 1$. -/
theorem isIvpSolutionOn_const_one :
    IsIvpSolutionOn (fun _ _ ↦ 0) 0 1 1 (fun _ ↦ 1) := by
  exact isIvpSolutionOn_iff.mpr ⟨rfl, fun t _ ↦ hasDerivWithinAt_const t (Set.Icc 0 1) 1⟩

/-- Non-vacuity witness: $u(t) = e^t - 2$ solves $u' = u + 2$ on $[0, 1]$ with $u(0) = -1$
(``). -/
theorem isIvpSolutionOn_exp_sub_two :
    IsIvpSolutionOn (fun _ y ↦ y + 2) 0 1 (-1) (fun t ↦ Real.exp t - 2) := by
  refine isIvpSolutionOn_iff.mpr ⟨by norm_num, fun t _ ↦ ?_⟩
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp s - 2) (Real.exp t - 2 + 2) t := by
    simpa using (Real.hasDerivAt_exp t).sub_const 2
  exact hd.hasDerivWithinAt

/-- Concrete sanity check: non-trivial `uniformGrid` evaluation and two-step `imqTwoPointDeriv`
consistency for $u' = u + 2$ at $u(0) = -1$. -/
theorem concrete_grid_and_bridge_sanity :
    uniformGrid 0 1 4 2 = 1 / 2 ∧ uniformGrid 0 1 4 2 ∈ Set.Icc 0 1 ∧
      imqTwoPointDeriv (-1)
        (imqEulerStep (fun _ y ↦ y + 2) (1 ^ 2) (1 / 2) 0 (-1)) (1 / 2) 1 = 1 := by
  refine ⟨by norm_num [uniformGrid_apply], uniformGrid_mem_Icc (by norm_num) (by omega), ?_⟩
  exact (imqTwoPointDeriv_imqEulerStep (fun _ y ↦ y + 2) 0 (-1) (h := 1 / 2)
    (by norm_num) 1).trans (by norm_num)

end Papers.arxiv_2105_05446

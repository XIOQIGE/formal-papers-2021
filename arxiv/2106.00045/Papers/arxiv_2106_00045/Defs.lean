module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faouzi Haddouchi, "Existence results for a
   generalized fractional boundary value problem in $b$-metric space", arXiv:2106.00045 (v1),
   https://arxiv.org/abs/2106.00045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.PsiHilfer.WeightedSpace
public import PaperLib.Analysis.FractionalCalculus.PsiHilfer.HigherOrder

import Mathlib.Tactic

/-!
# Shared Definitions for `arXiv:2106.00045v1`

Centralizes the problem-specific definitions, Green's function kernel, boundary value solution
predicate, and illustrative problem data for Faouzi Haddouchi, *Existence results for a
generalized fractional boundary value problem in $b$-metric space* (`arXiv:2106.00045v1`).

## Main declarations

- `Papers.arxiv_2106_00045.phiShift`, `Papers.arxiv_2106_00045.muConst`,
  `Papers.arxiv_2106_00045.lambdaRatio`, `Papers.arxiv_2106_00045.greensFun`,
  `Papers.arxiv_2106_00045.greensFun_eq_sum`.
- `Papers.arxiv_2106_00045.IsBvpSolution`, `Papers.arxiv_2106_00045.IsBvpSolution.congr`.
- `Papers.arxiv_2106_00045.ex1Scale`, `Papers.arxiv_2106_00045.ex1Nonlinearity`.
- `Papers.arxiv_2106_00045.ex2Scale`, `Papers.arxiv_2106_00045.ex2Nonlinearity`,
  `Papers.arxiv_2106_00045.ex2LipBound`.
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Real Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2106_00045

/-! ### 1. Green's Function and Auxiliary Scale Quantities -/

/-- Shifted scale function $\Phi(t) = \varphi(t) - \varphi(0)$. -/
def phiShift (φ : ℝ → ℝ) (t : ℝ) : ℝ := φ t - φ 0

/-- Definitional unfolding of `phiShift`. -/
lemma phiShift_def (φ : ℝ → ℝ) (t : ℝ) : phiShift φ t = φ t - φ 0 := by
  rw [phiShift]

/-- Evaluation of `phiShift` at the origin $0$. -/
@[simp, grind =]
lemma phiShift_zero (φ : ℝ → ℝ) : phiShift φ 0 = 0 := sub_self (φ 0)

/-- Boundary determinant constant
$\mu = (\alpha - 1)\varphi'(1) [\Phi(1)]^{\alpha - 2} - \beta [\Phi(\eta)]^{\alpha - 1}$. -/
noncomputable def muConst (φ : ℝ → ℝ) (α β η : ℝ) : ℝ :=
  (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2) - β * (phiShift φ η) ^ (α - 1)

/-- Definitional unfolding of `muConst`. -/
lemma muConst_def (φ : ℝ → ℝ) (α β η : ℝ) :
    muConst φ α β η =
      (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2) - β * (phiShift φ η) ^ (α - 1) := by
  rw [muConst]

/-- Ratio function $\Lambda(s, t) = \Phi(s) / \Phi(t)$. -/
noncomputable def lambdaRatio (φ : ℝ → ℝ) (s t : ℝ) : ℝ :=
  phiShift φ s / phiShift φ t

/-- Definitional unfolding of `lambdaRatio`. -/
lemma lambdaRatio_def (φ : ℝ → ℝ) (s t : ℝ) :
    lambdaRatio φ s t = phiShift φ s / phiShift φ t := by
  rw [lambdaRatio]

/-- Green's function $\mathcal{G}(t, s)$ (`\eqref{eq3}`) for the fractional boundary value problem
$D^{\alpha, \varphi} u + h = 0$ on $(0, 1)$, $u(0) = u'(0) = 0$, $u'(1) = \beta u(\eta)$. -/
noncomputable def greensFun (φ : ℝ → ℝ) (α β η t s : ℝ) : ℝ :=
  let μ := muConst φ α β η
  let main := (phiShift φ t) ^ (α - 1) *
    ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2))
  let betaTerm := (phiShift φ t) ^ (α - 1) * (β * (φ η - φ s) ^ (α - 1))
  let tTerm := μ * (φ t - φ s) ^ (α - 1)
  (1 / (μ * Real.Gamma α)) *
    if s ≤ min η t then main - betaTerm - tTerm
    else if t ≤ s ∧ s ≤ η then main - betaTerm
    else if η ≤ s ∧ s ≤ t then main - tTerm
    else main

/-- Definitional unfolding of `greensFun`. -/
lemma greensFun_def (φ : ℝ → ℝ) (α β η t s : ℝ) :
    greensFun φ α β η t s =
      let μ := muConst φ α β η
      let main := (phiShift φ t) ^ (α - 1) *
        ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2))
      let betaTerm := (phiShift φ t) ^ (α - 1) * (β * (φ η - φ s) ^ (α - 1))
      let tTerm := μ * (φ t - φ s) ^ (α - 1)
      (1 / (μ * Real.Gamma α)) *
        if s ≤ min η t then main - betaTerm - tTerm
        else if t ≤ s ∧ s ≤ η then main - betaTerm
        else if η ≤ s ∧ s ≤ t then main - tTerm
        else main := by
  rw [greensFun]

/-- Additive Heaviside-truncated decomposition of `greensFun` across all $(t, s) \in \mathbb{R}^2$.
-/
theorem greensFun_eq_sum {φ : ℝ → ℝ} {α β η t s : ℝ} :
    greensFun φ α β η t s =
      (1 / (muConst φ α β η * Real.Gamma α)) *
        ((phiShift φ t) ^ (α - 1) * ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2)) -
          (if s ≤ η then (phiShift φ t) ^ (α - 1) * (β * (φ η - φ s) ^ (α - 1)) else 0) -
          (if s ≤ t then muConst φ α β η * (φ t - φ s) ^ (α - 1) else 0)) := by
  rw [greensFun_def]
  by_cases hsη : s ≤ η <;> by_cases hst : s ≤ t
  · have hmin : s ≤ min η t := le_min hsη hst
    simp [hmin, hsη, hst]
  · have hmin : ¬ s ≤ min η t := fun h ↦ hst (h.trans (min_le_right _ _))
    have hts : t ≤ s := le_of_not_ge hst
    simp [hmin, hts, hsη, hst]
  · have hmin : ¬ s ≤ min η t := fun h ↦ hsη (h.trans (min_le_left _ _))
    have hηs : η ≤ s := le_of_not_ge hsη
    simp [hmin, hηs, hst, hsη]
  · have hmin : ¬ s ≤ min η t := fun h ↦ hsη (h.trans (min_le_left _ _))
    simp [hmin, hsη, hst]

/-! ### 2. Classical Three-Point Fractional BVP Solution Predicate -/

/-- Smoothness-compatible classical solution predicate for the linear $\varphi$-Riemann–Liouville
boundary value problem $D_{0^+}^{\alpha, \varphi} u(t) + h(t) = 0$ on $(0, 1)$,
$u(0) = u'(0) = 0$, $u'(1) = \beta u(\eta)$ (`\eqref{eq1}`–`\eqref{eq2}`). -/
structure IsBvpSolution (φ : ℝ → ℝ) (α β η : ℝ) (h u : ℝ → ℝ) : Prop where
  /-- Continuity of $u$ on $[0, 1]$. -/
  continuousOn : ContinuousOn u (Icc 0 1)
  /-- $C^2$-regularity of $\widetilde{I}_{0^+}^{3 - \alpha, \varphi} u \circ \varphi^{-1}$ on
  $[\varphi(0), \varphi(1)]$. -/
  contDiffOn_pred : ContDiffOn ℝ 2
    (unitalPsiRiemannLiouvilleIntegral φ (3 - α) 0 u ∘ IsPsiScale.invFun φ 0 1)
    (Icc (φ 0) (φ 1))
  /-- $C^3$-regularity of $\widetilde{I}_{0^+}^{3 - \alpha, \varphi} u \circ \varphi^{-1}$ on
  $(\varphi(0), \varphi(1))$. -/
  contDiffOn_top : ContDiffOn ℝ 3
    (unitalPsiRiemannLiouvilleIntegral φ (3 - α) 0 u ∘ IsPsiScale.invFun φ 0 1)
    (Ioo (φ 0) (φ 1))
  /-- Fractional differential equation $D_{0^+}^{\alpha, \varphi} u(t) + h(t) = 0$ on $(0, 1)$. -/
  eq_ode : ∀ t ∈ Ioo 0 1, psiRiemannLiouvilleDeriv φ α 0 u t + h t = 0
  /-- Homogeneous Dirichlet boundary condition $u(0) = 0$. -/
  bc_zero : u 0 = 0
  /-- Homogeneous derivative boundary condition $u'(0) = 0$ within $[0, 1]$. -/
  bc_deriv_zero : HasDerivWithinAt u 0 (Icc 0 1) 0
  /-- Nonlocal boundary condition $u'(1) = \beta u(\eta)$ within $[0, 1]$. -/
  bc_deriv_one : HasDerivWithinAt u (β * u η) (Icc 0 1) 1

/-- Congruence of `IsBvpSolution` under pointwise equality of $u$ on $[0, 1]$ and $h$ on $(0, 1)$
when $\eta \in [0, 1]$. -/
theorem IsBvpSolution.congr {φ : ℝ → ℝ} {α β η : ℝ} {h₁ h₂ u₁ u₂ : ℝ → ℝ}
    (hφ : IsPsiScale φ 0 1) (hη : η ∈ Icc (0 : ℝ) 1)
    (hu : EqOn u₁ u₂ (Icc 0 1)) (hh : EqOn h₁ h₂ (Ioo 0 1))
    (hsol : IsBvpSolution φ α β η h₁ u₁) :
    IsBvpSolution φ α β η h₂ u₂ := by
  have h_unital : EqOn
      (unitalPsiRiemannLiouvilleIntegral φ (3 - α) 0 u₁ ∘ IsPsiScale.invFun φ 0 1)
      (unitalPsiRiemannLiouvilleIntegral φ (3 - α) 0 u₂ ∘ IsPsiScale.invFun φ 0 1)
      (Icc (φ 0) (φ 1)) := by
    intro w hw
    have hs_cc : IsPsiScale.invFun φ 0 1 w ∈ Icc 0 1 := hφ.invFun_mem_Icc hw
    rw [Function.comp_apply, Function.comp_apply]
    rcases eq_or_lt_of_le hs_cc.1 with hs0 | hs0_pos
    · rw [← hs0]
      rcases eq_or_ne (3 - α) 0 with h3α | h3α
      · simp [h3α, hu ⟨le_rfl, zero_le_one⟩]
      · simp [unitalPsiRiemannLiouvilleIntegral_of_ne_zero h3α, psiRiemannLiouvilleIntegral_same]
    · exact unitalPsiRiemannLiouvilleIntegral_congr hs0_pos
        (fun z hz ↦ hu ⟨hz.1.le, hz.2.trans hs_cc.2⟩)
  refine ⟨hsol.continuousOn.congr hu.symm, hsol.contDiffOn_pred.congr h_unital.symm,
    hsol.contDiffOn_top.congr (h_unital.symm.mono Ioo_subset_Icc_self), ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [← psiRiemannLiouvilleDeriv_congr ht (hu.mono Ioo_subset_Icc_self), ← hh ht]
    exact hsol.eq_ode t ht
  · rw [← hu ⟨le_rfl, zero_le_one⟩]
    exact hsol.bc_zero
  · exact hsol.bc_deriv_zero.congr hu.symm (hu ⟨le_rfl, zero_le_one⟩).symm
  · rw [← hu hη]
    exact hsol.bc_deriv_one.congr hu.symm (hu ⟨zero_le_one, le_rfl⟩).symm

/-! ### 3. Problem Data for Illustrative Examples 4.1 and 4.2 -/

/-- Scale profile $\varphi_1(t) = \sin(\pi t / 4)$ for Example 4.1 (`\eqref{eq4.1}`). -/
noncomputable def ex1Scale (t : ℝ) : ℝ := sin (π * t / 4)

/-- Definitional unfolding of `ex1Scale`. -/
lemma ex1Scale_def (t : ℝ) : ex1Scale t = sin (π * t / 4) := by
  rw [ex1Scale]

/-- Linear nonnegative source $f_1(t, u) =
\frac{1}{16\sqrt{2}} \frac{\mu \Gamma(5 / 2)}{\varphi_1'(1) [\Phi_1(1)]^{3 / 2}} u$ for
Example 4.1 (`\eqref{eq4.1}`). -/
noncomputable def ex1Nonlinearity (_t u : ℝ) : ℝ :=
  (1 / (16 * √2)) *
    (muConst ex1Scale (5 / 2) 2 (1 / 2) * Gamma (5 / 2) /
      (deriv ex1Scale 1 * (phiShift ex1Scale 1) ^ (5 / 2 - 1 : ℝ))) * u

/-- Definitional unfolding of `ex1Nonlinearity`. -/
lemma ex1Nonlinearity_def (t u : ℝ) :
    ex1Nonlinearity t u =
      (1 / (16 * √2)) *
        (muConst ex1Scale (5 / 2) 2 (1 / 2) * Gamma (5 / 2) /
          (deriv ex1Scale 1 * (phiShift ex1Scale 1) ^ (5 / 2 - 1 : ℝ))) * u := by
  rw [ex1Nonlinearity]

/-- Scale profile $\varphi_2(t) = \frac{1}{2}\sqrt{1 + t}$ for Example 4.2 (`\eqref{eq4.2}`). -/
noncomputable def ex2Scale (t : ℝ) : ℝ := (1 / 2 : ℝ) * √(1 + t)

/-- Definitional unfolding of `ex2Scale`. -/
lemma ex2Scale_def (t : ℝ) : ex2Scale t = (1 / 2 : ℝ) * √(1 + t) := by
  rw [ex2Scale]

/-- Nonlinearity $f_2(t, u) = \frac{1}{10}\tan\bigl(\frac{\pi}{3} t\bigr)\cos^2 u -
\frac{1}{3} e^{t / 2} \frac{|u|}{1 + |u|}$ for Example 4.2 (`\eqref{eq4.2}`). -/
noncomputable def ex2Nonlinearity (t u : ℝ) : ℝ :=
  (1 / 10 : ℝ) * tan (π * t / 3) * (cos u) ^ 2 -
    (1 / 3 : ℝ) * exp (t / 2) * (|u| / (1 + |u|))

/-- Definitional unfolding of `ex2Nonlinearity`. -/
lemma ex2Nonlinearity_def (t u : ℝ) :
    ex2Nonlinearity t u =
      (1 / 10 : ℝ) * tan (π * t / 3) * (cos u) ^ 2 -
        (1 / 3 : ℝ) * exp (t / 2) * (|u| / (1 + |u|)) := by
  rw [ex2Nonlinearity]

/-- Lipschitz envelope $g(t) = \frac{1}{5}\tan\bigl(\frac{\pi}{3} t\bigr) +
\frac{1}{3} e^{t / 2}$ for `ex2Nonlinearity`. -/
noncomputable def ex2LipBound (t : ℝ) : ℝ :=
  (1 / 5 : ℝ) * tan (π * t / 3) + (1 / 3 : ℝ) * exp (t / 2)

/-- Definitional unfolding of `ex2LipBound`. -/
lemma ex2LipBound_def (t : ℝ) :
    ex2LipBound t = (1 / 5 : ℝ) * tan (π * t / 3) + (1 / 3 : ℝ) * exp (t / 2) := by
  rw [ex2LipBound]

end Papers.arxiv_2106_00045

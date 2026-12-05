module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Guo, Mahir Hadžić, Juhi Jang, Matthew
   Schrecker, "Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions",
   arXiv:2107.12056v1, https://arxiv.org/abs/2107.12056v1, DOI:
   https://doi.org/10.1007/s00205-022-01827-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2107_12056.Defs

import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Non-Sonic Self-Similar Euler-Poisson ODE Theory, Flow Identities, and Critical-Point Signs

Local and global non-sonic ordinary differential equation theory for the self-similar polytropic
Euler-Poisson system (`arxiv-2107.12056`), together with algebraic flow derivative identities,
weighted scaling invariants, the far-field comparison equation, and critical-point second- and
third-derivative sign theorems for the relative velocity $\omega$.

## Main declarations

- `epAutonomousVec`, `analyticAt_epAutonomousVec`: autonomous vector
  field lifting $(y, \rho, \omega) \mapsto (1, \overline{\mathcal{F}}, \overline{\mathcal{G}})$ on
  $\mathbb{R}^3$ and its real-analyticity away from $y = 0$, $\rho \le 0$, and sonic points.
- `eqOn_of_isEulerPoissonSolOn_Icc`,
  `eqOn_of_isEulerPoissonSolOn_isPreconnected`,
  `analyticOnNhd_of_isEulerPoissonSolOn_isOpen`,
  `contDiffOn_of_isEulerPoissonSolOn_isOpen`: global uniqueness on compact intervals
  and preconnected subsets of $\mathbb{R}$, and automatic real-analyticity ($C^\omega$, hence
  $C^\infty$) of every non-sonic $C^1$ solution on open sets.
- `exists_picard_step_nonSonic`: quantitative local existence, uniqueness, interior
  real-analyticity, and trajectory bounds (`\label{prop:Picard}`, repaired) with uniform step size
  $\delta \in (0, y_0)$ independent of $(\bar\rho, \bar\omega)$.
- `epOmegaRHS_eq_sub_div_mul_epRhoRHS`,
  `hasDerivWithinAt_omega_invariance1`, `hasDerivWithinAt_rho_mul_omega`,
  `hasDerivWithinAt_cube_mul_rho_mul_omega`,
  `hasDerivWithinAt_weighted_rho`,
  `hasDerivWithinAt_weighted_rho_mul_omega`,
  `hasDerivWithinAt_weighted_omega`, `hasDerivWithinAt_weighted_omega_sq`,
  `hasDerivWithinAt_two_sub_gamma_sub_omega`, `hasDerivWithinAt_epH`,
  `hasDerivWithinAt_epH_expanded`, `hasDerivWithinAt_epG` (and two-sided
  `HasDerivAt` counterparts): flow derivative and weighted $y^{2/(2 - \gamma)}$ identities.
- `farFieldCompF`, `farFieldCompF_farField`,
  `hasDerivWithinAt_farFieldCompF`, `hasDerivAt_farFieldCompF`:
  far-field comparison function $f(y)$ and its exact evolution equation (`\label{eq:f'2}`).
- `deriv_deriv_omega_at_critical`,
  `epH_pos_of_deriv_omega_eq_zero_of_supersonic`,
  `deriv_deriv_omega_pos_of_supersonic`,
  `deriv3_omega_neg_of_critical`: exact $\omega''(y_0)$ factorization at critical
  points, strict convexity $\omega''(y_0) > 0$ in the supersonic regime, and strict negativity
  $\omega^{(3)}(y_0) < 0$ at degenerate critical points (`\label{lemma:omega3}`).
- `witness_unique_friedman_subsonic`,
  `witness_farFieldCompF_farField_zero_and_friedman_pos`: concrete witnesses on the
  Friedman and far-field solutions.

## Source correspondence

Corresponds to `Arxiv_v1.tex`:
- Appendix A (`\label{A:EU}`, `\label{prop:Picard}`, `\label{E:FDEF}`, `\label{E:GDEF}`): §§1–2.
- Section 3 (`\label{eq:invariance1}`, `\label{eq:weightedrho'}`, `\label{eq:weightedomega'}`,
  `\label{eq:weightedomega2'}`, `\label{eq:2-ga-om}`, `\label{eq:h'}`,
  `\label{lemma:rightmonotonicity}` lines 1726–1775): §§3–4.
- Section 4 (`\label{eq:momentum}`, `\label{lemma:omega3}`, `\label{eq:f'2}`,
  `\label{eq:2-g-om}`): §§3–4.

## Formalization notes

- **`\label{prop:Picard}` (`Arxiv_v1.tex` lines 2658–2660)**: (a) $\delta \in (0, y_0)$ is needed
  so $0 \notin [y_0 - \delta, y_0 + \delta]$; (b) line 2660 prints initial-point values
  $\bar\rho, \bar\omega, |G(y_0, \bar\rho, \bar\omega)|$ instead of the trajectory bounds on
  $[y_0 - \delta, y_0 + \delta]$ proved in lines 2690–2704 and used in `\label{lemma:extension}`.
- **Proof of `\label{lemma:rightmonotonicity}` (`Arxiv_v1.tex` line 1764)**: Line 1764 reverses the
  sign of $-h$ in $\frac{4\pi}{4 - 3\gamma}\rho\omega = 2\omega^2 + (\gamma - 1)\omega +
  (\gamma - 1)(2 - \gamma) - h$; `deriv_deriv_omega_at_critical` gives the exact
  factored formula for $\omega''(y_0)$, proving $\omega''(y_0) > 0$ directly.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology
open scoped NNReal

namespace Papers.arxiv_2107_12056

/-! ### 1. Autonomous Lifting, Global Uniqueness, and Automatic Real-Analyticity -/

section AutonomousODE

/-- Autonomous vector field $(1, \overline{\mathcal{F}}(y, \rho, \omega),
\overline{\mathcal{G}}(y, \rho, \omega))$ on $\mathbb{R}^3$ lifting the non-sonic Euler-Poisson
system. -/
def epAutonomousVec (γ : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1, epRhoRHS γ z.1 z.2.1 z.2.2, epOmegaRHS γ z.1 z.2.1 z.2.2)

theorem epAutonomousVec_def (γ : ℝ) (z : ℝ × ℝ × ℝ) :
    epAutonomousVec γ z = (1, epRhoRHS γ z.1 z.2.1 z.2.2, epOmegaRHS γ z.1 z.2.1 z.2.2) := rfl

@[simp, grind =]
theorem epAutonomousVec_fst (γ : ℝ) (z : ℝ × ℝ × ℝ) : (epAutonomousVec γ z).1 = 1 := rfl

@[simp, grind =]
theorem epAutonomousVec_snd_fst (γ : ℝ) (z : ℝ × ℝ × ℝ) :
    (epAutonomousVec γ z).2.1 = epRhoRHS γ z.1 z.2.1 z.2.2 := rfl

@[simp, grind =]
theorem epAutonomousVec_snd_snd (γ : ℝ) (z : ℝ × ℝ × ℝ) :
    (epAutonomousVec γ z).2.2 = epOmegaRHS γ z.1 z.2.1 z.2.2 := rfl

private lemma analyticAt_rpow_const_of_pos {x₀ : ℝ} (hx₀ : 0 < x₀) (p : ℝ) :
    AnalyticAt ℝ (fun x : ℝ ↦ x ^ p) x₀ := by
  have hshift : AnalyticAt ℝ (fun x : ℝ ↦ (x - x₀) * x₀⁻¹) x₀ :=
    (analyticAt_id.sub analyticAt_const).mul analyticAt_const
  have hcomp : AnalyticAt ℝ (fun x : ℝ ↦ (1 + (x - x₀) * x₀⁻¹) ^ p) x₀ :=
    (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := p)).analyticAt.comp_of_eq hshift (by simp)
  refine ((analyticAt_const (v := x₀ ^ p)).mul hcomp).congr ?_
  filter_upwards [Ioi_mem_nhds hx₀] with x hx
  have h1 : x₀ * (1 + (x - x₀) * x₀⁻¹) = x := by field_simp [hx₀.ne']; ring
  have hpos : 0 ≤ 1 + (x - x₀) * x₀⁻¹ := ((mul_pos_iff_of_pos_left hx₀).mp (by rwa [h1])).le
  simp only [Pi.mul_apply]; rw [← Real.mul_rpow hx₀.le hpos, h1]

private lemma analyticAt_epG {γ y₀ ρ₀ ω₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ epG γ z.1 z.2.1 z.2.2) (y₀, ρ₀, ω₀) := by
  have hy : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.1) (y₀, ρ₀, ω₀) := analyticAt_fst
  have hρ : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (y₀, ρ₀, ω₀) :=
    analyticAt_fst.comp analyticAt_snd
  have hω : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (y₀, ρ₀, ω₀) :=
    analyticAt_snd.comp analyticAt_snd
  have hrpow : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.2.1 ^ (γ - 1)) (y₀, ρ₀, ω₀) :=
    (analyticAt_rpow_const_of_pos hρ₀ (γ - 1)).comp_of_eq hρ rfl
  exact ((analyticAt_const.mul hrpow).sub ((hy.pow 2).mul (hω.pow 2))).congr
    (Eventually.of_forall fun z ↦ (epG_def γ z.1 z.2.1 z.2.2).symm)

private lemma analyticAt_epH (γ y₀ ρ₀ ω₀ : ℝ) :
    AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ epH γ z.2.1 z.2.2) (y₀, ρ₀, ω₀) := by
  have hρ : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (y₀, ρ₀, ω₀) :=
    analyticAt_fst.comp analyticAt_snd
  have hω : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (y₀, ρ₀, ω₀) :=
    analyticAt_snd.comp analyticAt_snd
  exact ((((analyticAt_const.mul (hω.pow 2)).add (analyticAt_const.mul hω)).add
    analyticAt_const).sub ((analyticAt_const.mul hρ).mul hω)).congr
    (Eventually.of_forall fun z ↦ (epH_def γ z.2.1 z.2.2).symm)

/-- The lifted autonomous Euler-Poisson vector field `epAutonomousVec γ` is real-analytic at every
state $(y_0, \rho_0, \omega_0)$ with $y_0 \neq 0$, $\rho_0 > 0$, and $G(y_0, \rho_0, \omega_0)
\neq 0$. -/
theorem analyticAt_epAutonomousVec {γ y₀ ρ₀ ω₀ : ℝ}
    (hy₀ : y₀ ≠ 0) (hρ₀ : 0 < ρ₀) (hG₀ : epG γ y₀ ρ₀ ω₀ ≠ 0) :
    AnalyticAt ℝ (epAutonomousVec γ) (y₀, ρ₀, ω₀) := by
  have hy : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.1) (y₀, ρ₀, ω₀) := analyticAt_fst
  have hρ : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (y₀, ρ₀, ω₀) :=
    analyticAt_fst.comp analyticAt_snd
  have hω : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (y₀, ρ₀, ω₀) :=
    analyticAt_snd.comp analyticAt_snd
  have hG := analyticAt_epG (γ := γ) (y₀ := y₀) (ω₀ := ω₀) hρ₀
  have hH := analyticAt_epH γ y₀ ρ₀ ω₀
  have hFrho := (((hy.mul hρ).mul hH).div hG hG₀).congr
    (Eventually.of_forall fun z ↦ (epRhoRHS_def γ z.1 z.2.1 z.2.2).symm)
  have hGom := (((analyticAt_const.sub (analyticAt_const.mul hω)).div hy hy₀).sub
    (((hy.mul hω).mul hH).div hG hG₀)).congr
    (Eventually.of_forall fun z ↦ (epOmegaRHS_def γ z.1 z.2.1 z.2.2).symm)
  exact (analyticAt_const.prod (hFrho.prod hGom)).congr
    (Eventually.of_forall fun z ↦ (epAutonomousVec_def γ z).symm)

private lemma hasDerivWithinAt_lifted_of_sol {γ : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) {y : ℝ} (hy : y ∈ S) :
    HasDerivWithinAt (fun t ↦ (t, ρ t, ω t)) (epAutonomousVec γ (y, ρ y, ω y)) S y := by
  rw [isEulerPoissonSolOn_def] at hsol
  rcases hsol.2.2 y hy with ⟨_, _, _, hdρ, hdω⟩
  rw [epAutonomousVec_def]
  exact (hasDerivWithinAt_id y S).prodMk (hdρ.prodMk hdω)

/-- **Uniqueness on compact intervals**: any two non-sonic solutions of the self-similar
Euler-Poisson ODE system on $[a, b]$ that agree at a point $y_0 \in [a, b]$ coincide on $[a, b]$. -/
theorem eqOn_of_isEulerPoissonSolOn_Icc {γ a b y₀ : ℝ} {ρ₁ ω₁ ρ₂ ω₂ : ℝ → ℝ}
    (hy₀ : y₀ ∈ Set.Icc a b)
    (hsol₁ : IsEulerPoissonSolOn γ (Set.Icc a b) ρ₁ ω₁)
    (hsol₂ : IsEulerPoissonSolOn γ (Set.Icc a b) ρ₂ ω₂)
    (hρ₀ : ρ₁ y₀ = ρ₂ y₀) (hω₀ : ω₁ y₀ = ω₂ y₀) :
    Set.EqOn ρ₁ ρ₂ (Set.Icc a b) ∧ Set.EqOn ω₁ ω₂ (Set.Icc a b) := by
  let Z₁ : ℝ → ℝ × ℝ × ℝ := fun y ↦ (y, ρ₁ y, ω₁ y)
  let Z₂ : ℝ → ℝ × ℝ × ℝ := fun y ↦ (y, ρ₂ y, ω₂ y)
  have hZ₁ : ∀ y ∈ Set.Icc a b,
      HasDerivWithinAt Z₁ (epAutonomousVec γ (Z₁ y)) (Set.Icc a b) y :=
    fun _ hy ↦ hasDerivWithinAt_lifted_of_sol hsol₁ hy
  have hZ₂ : ∀ y ∈ Set.Icc a b,
      HasDerivWithinAt Z₂ (epAutonomousVec γ (Z₂ y)) (Set.Icc a b) y :=
    fun _ hy ↦ hasDerivWithinAt_lifted_of_sol hsol₂ hy
  have hP : ∀ y ∈ Set.Icc a b, AnalyticAt ℝ (epAutonomousVec γ) (Z₁ y) := by
    intro y hy; rw [isEulerPoissonSolOn_def] at hsol₁
    rcases hsol₁.2.2 y hy with ⟨hy_ne, hρ_pos, hG_ne, _, _⟩
    exact analyticAt_epAutonomousVec hy_ne hρ_pos hG_ne
  have heq := ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode hy₀ (by simp [Z₁, Z₂, hρ₀, hω₀])
    (fun y hy ↦ (hZ₁ y hy).continuousWithinAt) (fun y hy ↦ (hZ₂ y hy).continuousWithinAt)
    hZ₁ hZ₂ hP
  exact ⟨fun _ hy ↦ congrArg (fun z ↦ z.2.1) (heq hy),
    fun _ hy ↦ congrArg (fun z ↦ z.2.2) (heq hy)⟩

private lemma isEulerPoissonSolOn_mono {γ : ℝ} {S T : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hTS : T ⊆ S) :
    IsEulerPoissonSolOn γ T ρ ω := by
  rw [isEulerPoissonSolOn_def] at hsol ⊢
  rcases hsol with ⟨hCρ, hCω, hpt⟩
  refine ⟨hCρ.mono hTS, hCω.mono hTS, fun y hy ↦ ?_⟩
  rcases hpt y (hTS hy) with ⟨hy0, hρpos, hG0, hdρ, hdω⟩
  exact ⟨hy0, hρpos, hG0, hdρ.mono hTS, hdω.mono hTS⟩

/-- **Global uniqueness on preconnected sets**: on any preconnected set $S \subseteq \mathbb{R}$,
two non-sonic solutions of the self-similar Euler-Poisson system agreeing at $y_0 \in S$ coincide
throughout $S$. -/
theorem eqOn_of_isEulerPoissonSolOn_isPreconnected {γ y₀ : ℝ} {S : Set ℝ}
    {ρ₁ ω₁ ρ₂ ω₂ : ℝ → ℝ} (hS : IsPreconnected S) (hy₀ : y₀ ∈ S)
    (hsol₁ : IsEulerPoissonSolOn γ S ρ₁ ω₁) (hsol₂ : IsEulerPoissonSolOn γ S ρ₂ ω₂)
    (hρ₀ : ρ₁ y₀ = ρ₂ y₀) (hω₀ : ω₁ y₀ = ω₂ y₀) :
    Set.EqOn ρ₁ ρ₂ S ∧ Set.EqOn ω₁ ω₂ S := by
  have hpoint : ∀ y ∈ S, ρ₁ y = ρ₂ y ∧ ω₁ y = ω₂ y := by
    intro y hy
    have haS : min y y₀ ∈ S := by rcases min_choice y y₀ with h | h <;> rwa [h]
    have hbS : max y y₀ ∈ S := by rcases max_choice y y₀ with h | h <;> rwa [h]
    have hsub : Set.Icc (min y y₀) (max y y₀) ⊆ S := hS.Icc_subset haS hbS
    have heq := eqOn_of_isEulerPoissonSolOn_Icc ⟨min_le_right y y₀, le_max_right y y₀⟩
      (isEulerPoissonSolOn_mono hsol₁ hsub) (isEulerPoissonSolOn_mono hsol₂ hsub) hρ₀ hω₀
    exact ⟨heq.1 ⟨min_le_left y y₀, le_max_left y y₀⟩,
      heq.2 ⟨min_le_left y y₀, le_max_left y y₀⟩⟩
  exact ⟨fun y hy ↦ (hpoint y hy).1, fun y hy ↦ (hpoint y hy).2⟩

/-- **Automatic real-analyticity on open sets**: every non-sonic $C^1$ solution $(\rho, \omega)$ of
the self-similar Euler-Poisson system on an open set $U \subseteq \mathbb{R}$ is real-analytic on a
neighborhood of every point of $U$. -/
theorem analyticOnNhd_of_isEulerPoissonSolOn_isOpen {γ : ℝ} {U : Set ℝ} {ρ ω : ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsEulerPoissonSolOn γ U ρ ω) :
    AnalyticOnNhd ℝ ρ U ∧ AnalyticOnNhd ℝ ω U := by
  have hpoint : ∀ y ∈ U, AnalyticAt ℝ ρ y ∧ AnalyticAt ℝ ω y := by
    intro y hy
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hy
    let a := y - r / 2
    let b := y + r / 2
    have hsub : Set.Icc a b ⊆ U := fun t ht ↦ hball <| by
      dsimp only [a, b] at ht
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsol_Icc := isEulerPoissonSolOn_mono hsol hsub
    have hP : ∀ t ∈ Set.Icc a b, AnalyticAt ℝ (epAutonomousVec γ) (t, ρ t, ω t) := by
      intro t ht; rw [isEulerPoissonSolOn_def] at hsol_Icc
      rcases hsol_Icc.2.2 t ht with ⟨ht_ne, hρ_pos, hG_ne, _, _⟩
      exact analyticAt_epAutonomousVec ht_ne hρ_pos hG_ne
    have hZ_an := ODE.analyticOnNhd_Ioo_of_hasDerivWithinAt_Icc
      (fun _ ht ↦ hasDerivWithinAt_lifted_of_sol hsol_Icc ht) hP
    have hZy := hZ_an y ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    exact ⟨(analyticAt_fst.comp analyticAt_snd).comp hZy,
      (analyticAt_snd.comp analyticAt_snd).comp hZy⟩
  exact ⟨fun y hy ↦ (hpoint y hy).1, fun y hy ↦ (hpoint y hy).2⟩

/-- Every non-sonic solution $(\rho, \omega)$ on an open set $U$ is $C^\infty$
(`ContDiffOn ℝ ⊤`). -/
theorem contDiffOn_of_isEulerPoissonSolOn_isOpen {γ : ℝ} {U : Set ℝ} {ρ ω : ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsEulerPoissonSolOn γ U ρ ω) :
    ContDiffOn ℝ ⊤ ρ U ∧ ContDiffOn ℝ ⊤ ω U := by
  obtain ⟨hρ, hω⟩ := analyticOnNhd_of_isEulerPoissonSolOn_isOpen hU hsol
  exact ⟨hρ.contDiffOn_of_completeSpace, hω.contDiffOn_of_completeSpace⟩

/-- At any interior point $y$ of $S$ (`S ∈ 𝓝 y`), a non-sonic solution $(\rho, \omega)$ on $S$ has
two-sided derivatives given by `epRhoRHS` and `epOmegaRHS`. -/
theorem hasDerivAt_of_isEulerPoissonSolOn_nhds {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y) :
    HasDerivAt ρ (epRhoRHS γ y (ρ y) (ω y)) y ∧
      HasDerivAt ω (epOmegaRHS γ y (ρ y) (ω y)) y := by
  have hy : y ∈ S := mem_of_mem_nhds hS
  rw [isEulerPoissonSolOn_def] at hsol
  rcases hsol.2.2 y hy with ⟨_, _, _, hdρ, hdω⟩
  exact ⟨hdρ.hasDerivAt hS, hdω.hasDerivAt hS⟩

private lemma hasDerivWithinAt_fst_of_prod {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F × G} {a : F} {b : G} {s : Set ℝ} {x : ℝ}
    (h : HasDerivWithinAt f (a, b) s x) :
    HasDerivWithinAt (fun t ↦ (f t).1) a s x := by
  simpa using h.hasFDerivWithinAt.fst.hasDerivWithinAt

private lemma hasDerivWithinAt_snd_of_prod {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F × G} {a : F} {b : G} {s : Set ℝ} {x : ℝ}
    (h : HasDerivWithinAt f (a, b) s x) :
    HasDerivWithinAt (fun t ↦ (f t).2) b s x := by
  simpa using h.hasFDerivWithinAt.snd.hasDerivWithinAt

end AutonomousODE

/-! ### 2. Quantitative Local Existence, Uniqueness, and Trajectory Bounds -/

section PicardStep

private lemma exists_local_picard_ball_data {γ y₀ r₀ : ℝ} (hy₀ : 0 < y₀) (hr₀ : 0 < r₀)
    (p : ℝ × ℝ × ℝ) (hp_y : p.1 = y₀) (hp_ρ : 0 < p.2.1) (hp_G : epG γ p.1 p.2.1 p.2.2 ≠ 0) :
    ∃ (ε : ℝ) (_ : 0 < ε) (a' r' L K_lip : ℝ≥0),
      0 < (r' : ℝ) ∧ (a' : ℝ) ≤ r₀ / 3 ∧ (r' : ℝ) ≤ r₀ / 3 ∧
      IsPicardLindelof (fun _ ↦ epAutonomousVec γ)
        (tmin := y₀ - ε) (tmax := y₀ + ε)
        ⟨y₀, ⟨by linarith, by linarith⟩⟩ p a' r' L K_lip := by
  have hcd : ContDiffAt ℝ 1 (epAutonomousVec γ) p :=
    ((analyticAt_epAutonomousVec (hp_y ▸ hy₀.ne') hp_ρ hp_G).contDiffAt).of_le le_top
  obtain ⟨ε₁, hε₁, a₁, r₁, L₁, K₁, hr₁, hpl₁⟩ := IsPicardLindelof.of_contDiffAt_one hcd
  have ha₁_pos : 0 < a₁ := by
    have hmul := (hpl₁ y₀).mul_max_le
    have hnn : (0 : ℝ) ≤ (L₁ : ℝ) * max (y₀ + ε₁ - y₀) (y₀ - (y₀ - ε₁)) := by
      have : 0 ≤ max (y₀ + ε₁ - y₀) (y₀ - (y₀ - ε₁)) := le_max_of_le_left (by linarith)
      positivity
    have hr₁' : (0 : ℝ) < r₁ := hr₁
    exact_mod_cast (by linarith : (0 : ℝ) < a₁)
  let r_cap : ℝ≥0 := ⟨r₀ / 3, by positivity⟩
  let a' : ℝ≥0 := min a₁ r_cap
  have ha'_pos : 0 < a' := lt_min ha₁_pos (by exact_mod_cast (show 0 < r₀ / 3 by positivity))
  let r' : ℝ≥0 := a' / 2
  have hr'_pos : 0 < (r' : ℝ) := by
    change 0 < (a' : ℝ) / 2; have : 0 < (a' : ℝ) := ha'_pos; linarith
  obtain ⟨ε', hε', hpl'⟩ :=
    (hpl₁ y₀).exists_shrink_radius hε₁ (min_le_left a₁ r_cap) (NNReal.half_lt_self ha'_pos.ne')
  exact ⟨ε', hε', a', r', L₁, K₁, hr'_pos, by exact_mod_cast (min_le_right a₁ r_cap),
    by change (a' : ℝ) / 2 ≤ r₀ / 3; linarith [show (a' : ℝ) ≤ r₀ / 3 from
      by exact_mod_cast (min_le_right a₁ r_cap)], hpl'⟩

private lemma exists_uniform_delta_autonomous {γ y₀ M η r₀ : ℝ}
    (hy₀ : 0 < y₀) (hM : 0 < M) (hη : 0 < η) (hr₀ : 0 < r₀) :
    let B : Set (ℝ × ℝ × ℝ) :=
      Set.Icc (y₀ / 2) (3 * y₀ / 2) ×ˢ
        (Set.Icc (1 / (2 * M)) (2 * M) ×ˢ Set.Icc (-(2 * M)) (2 * M))
    let K : Set (ℝ × ℝ × ℝ) :=
      {z ∈ B | z.1 = y₀ ∧ 1 / M ≤ z.2.1 ∧ |z.2.1| + |z.2.2| ≤ M ∧ η ≤ |epG γ y₀ z.2.1 z.2.2|}
    ∃ δ ∈ Set.Ioo 0 y₀, δ ≤ y₀ / 2 ∧
      ∀ w ∈ K, ∃ Z : ℝ → ℝ × ℝ × ℝ,
        Z y₀ = w ∧
        (∀ y ∈ Set.Icc (y₀ - δ) (y₀ + δ),
          HasDerivWithinAt Z (epAutonomousVec γ (Z y)) (Set.Icc (y₀ - δ) (y₀ + δ)) y) ∧
        (∀ y ∈ Set.Icc (y₀ - δ) (y₀ + δ), dist (Z y) w < r₀) := by
  intro B K
  have hB_compact : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_compact : IsCompact K := by
    refine hB_compact.of_isClosed_subset ?_ (fun _ hz ↦ hz.1)
    have hclosed_B : IsClosed B := isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
    have hclosed_eq :
        IsClosed {z : ℝ × ℝ × ℝ | z.1 = y₀ ∧ 1 / M ≤ z.2.1 ∧ |z.2.1| + |z.2.2| ≤ M} :=
      (isClosed_eq continuous_fst continuous_const).inter
        ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
          (isClosed_le ((continuous_fst.comp continuous_snd).norm.add
            (continuous_snd.comp continuous_snd).norm) continuous_const))
    have hG0_cont : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ |epG γ y₀ z.2.1 z.2.2|) B := by
      refine ContinuousOn.abs (fun z hz ↦ ?_)
      have hρ_pos : 0 < z.2.1 := lt_of_lt_of_le (by positivity) hz.2.1.1
      exact ((analyticAt_epG (γ := γ) (y₀ := y₀) (ω₀ := z.2.2) hρ_pos).comp_of_eq
        ((analyticAt_const (v := y₀)).prod (analyticAt_snd (p := z))) rfl
        |>.continuousAt.continuousWithinAt)
    have hclosed_G : IsClosed (B ∩ {z : ℝ × ℝ × ℝ | η ≤ |epG γ y₀ z.2.1 z.2.2|}) :=
      hG0_cont.preimage_isClosed_of_isClosed hclosed_B isClosed_Ici
    have hK_eq : K = (B ∩ {z : ℝ × ℝ × ℝ | η ≤ |epG γ y₀ z.2.1 z.2.2|}) ∩
        {z : ℝ × ℝ × ℝ | z.1 = y₀ ∧ 1 / M ≤ z.2.1 ∧ |z.2.1| + |z.2.2| ≤ M} := by
      ext z; simp only [K, mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [hK_eq]; exact hclosed_G.inter hclosed_eq
  have hloc : ∀ p : K, ∃ (ε : ℝ) (_ : 0 < ε) (a' r' L K_lip : ℝ≥0),
      0 < (r' : ℝ) ∧ (a' : ℝ) ≤ r₀ / 3 ∧ (r' : ℝ) ≤ r₀ / 3 ∧
      IsPicardLindelof (fun _ ↦ epAutonomousVec γ)
        (tmin := y₀ - ε) (tmax := y₀ + ε)
        ⟨y₀, ⟨by linarith, by linarith⟩⟩ p.1 a' r' L K_lip := by
    intro ⟨p, hp⟩
    refine exists_local_picard_ball_data hy₀ hr₀ p hp.2.1
      (lt_of_lt_of_le (one_div_pos.mpr hM) hp.2.2.1) fun h0 ↦ ?_
    have hge := hp.2.2.2.2; rw [hp.2.1] at h0; rw [h0, abs_zero] at hge; linarith
  classical
  choose ε_fn hε_fn a_fn r_fn L_fn K_fn hr_pos ha_le hr_le hpl_fn using hloc
  obtain ⟨F, hF_cover⟩ := hK_compact.elim_finite_subcover
    (fun p : K ↦ Metric.ball p.1 (r_fn p : ℝ)) (fun _ ↦ Metric.isOpen_ball)
    (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_pos ⟨z, hz⟩)⟩)
  let δ : ℝ := if hF : F.Nonempty then min (y₀ / 2) (F.inf' hF ε_fn) else y₀ / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hF
    · exact lt_min (by positivity) ((Finset.lt_inf'_iff hF).mpr fun p _ ↦ hε_fn p)
    · positivity
  have hδ_le_half : δ ≤ y₀ / 2 := by
    dsimp only [δ]
    split_ifs with hF
    · exact min_le_left _ _
    · exact le_rfl
  refine ⟨δ, ⟨hδ_pos, by linarith⟩, hδ_le_half, fun w hw_K ↦ ?_⟩
  obtain ⟨p, hpF_mem, hw_ball⟩ : ∃ p ∈ F, w ∈ Metric.ball p.1 (r_fn p : ℝ) := by
    simpa using hF_cover hw_K
  have hδ_le_ε : δ ≤ ε_fn p := by
    dsimp only [δ]; rw [dite_eq_left ⟨p, hpF_mem⟩]
    exact (min_le_right _ _).trans (Finset.inf'_le ε_fn hpF_mem)
  have hw_cball : w ∈ Metric.closedBall p.1 (r_fn p : ℝ) := Metric.ball_subset_closedBall hw_ball
  let t₀_sub : Set.Icc (y₀ - δ) (y₀ + δ) := ⟨y₀, ⟨by linarith, by linarith⟩⟩
  have hpl_δ := (hpl_fn p).shrink_time t₀_sub rfl (by linarith) (by linarith)
  obtain ⟨α, hα_fix⟩ := ODE.FunSpace.exists_isFixedPt_next hpl_δ hw_cball
  refine ⟨α.compProj, ?_, ?_, ?_⟩
  · change α.compProj t₀_sub.1 = w
    rw [ODE.FunSpace.compProj_val, ← hα_fix, ODE.FunSpace.next_apply₀]
  · intro y hy
    refine (ODE.hasDerivWithinAt_picard_Icc t₀_sub.2 hpl_δ.continuousOn_uncurry
      α.continuous_compProj.continuousOn
      (fun _ _ ↦ α.compProj_mem_closedBall hpl_δ.mul_max_le) w hy).congr_of_mem ?_ hy
    intro t ht; nth_rw 1 [← hα_fix]
    rw [ODE.FunSpace.compProj_of_mem ht, ODE.FunSpace.next_apply]
  · intro y _
    have hd1 : dist (α.compProj y) p.1 ≤ (a_fn p : ℝ) :=
      Metric.mem_closedBall.mp (α.compProj_mem_closedBall hpl_δ.mul_max_le)
    have hd2 : dist p.1 w ≤ (r_fn p : ℝ) := by
      rw [dist_comm]; exact Metric.mem_closedBall.mp hw_cball
    linarith [dist_triangle (α.compProj y) p.1 w, ha_le p, hr_le p]

/-- **Quantitative local existence, uniqueness, and trajectory bounds away from singular points**:
given $\gamma \in \mathbb{R}$, $y_0 > 0$, $M > 0$, and $\eta > 0$, there exists a uniform step size
$\delta \in (0, y_0)$ (depending only on $\gamma$, $y_0$, $M$, and $\eta$) such that for every
$(\bar\rho, \bar\omega)$ with $\frac{1}{M} \le \bar\rho$, $|\bar\rho| + |\bar\omega| \le M$, and
$\eta \le |G(y_0, \bar\rho, \bar\omega)|$, there exists a unique non-sonic solution $(\rho, \omega)$
on $[y_0 - \delta, y_0 + \delta]$, real-analytic on $(y_0 - \delta, y_0 + \delta)$, taking
$(\bar\rho, \bar\omega)$ at $y_0$, and satisfying the trajectory and sign-preservation bounds on
$[y_0 - \delta, y_0 + \delta]$. -/
theorem exists_picard_step_nonSonic (γ : ℝ) {y₀ M η : ℝ}
    (hy₀ : 0 < y₀) (hM : 0 < M) (hη : 0 < η) :
    ∃ δ ∈ Set.Ioo 0 y₀,
      ∀ ρ_bar ω_bar : ℝ,
        1 / M ≤ ρ_bar →
        |ρ_bar| + |ω_bar| ≤ M →
        η ≤ |epG γ y₀ ρ_bar ω_bar| →
        ∃ ρ ω : ℝ → ℝ,
          IsEulerPoissonSolOn γ (Set.Icc (y₀ - δ) (y₀ + δ)) ρ ω ∧
          ρ y₀ = ρ_bar ∧ ω y₀ = ω_bar ∧
          AnalyticOnNhd ℝ ρ (Set.Ioo (y₀ - δ) (y₀ + δ)) ∧
          AnalyticOnNhd ℝ ω (Set.Ioo (y₀ - δ) (y₀ + δ)) ∧
          (∀ y ∈ Set.Icc (y₀ - δ) (y₀ + δ),
            1 / (2 * M) ≤ ρ y ∧
            |ρ y| + |ω y| ≤ 2 * M ∧
            η / 4 ≤ |epG γ y (ρ y) (ω y)| ∧
            (η ≤ epG γ y₀ ρ_bar ω_bar → η / 4 ≤ epG γ y (ρ y) (ω y)) ∧
            (epG γ y₀ ρ_bar ω_bar ≤ -η → epG γ y (ρ y) (ω y) ≤ -η / 4)) ∧
          (∀ ρ' ω' : ℝ → ℝ,
            IsEulerPoissonSolOn γ (Set.Icc (y₀ - δ) (y₀ + δ)) ρ' ω' →
            ρ' y₀ = ρ_bar → ω' y₀ = ω_bar →
            Set.EqOn ρ' ρ (Set.Icc (y₀ - δ) (y₀ + δ)) ∧
              Set.EqOn ω' ω (Set.Icc (y₀ - δ) (y₀ + δ))) := by
  let B : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (y₀ / 2) (3 * y₀ / 2) ×ˢ
      (Set.Icc (1 / (2 * M)) (2 * M) ×ˢ Set.Icc (-(2 * M)) (2 * M))
  have hB_compact : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hG_uc : UniformContinuousOn (fun z : ℝ × ℝ × ℝ ↦ epG γ z.1 z.2.1 z.2.2) B :=
    hB_compact.uniformContinuousOn_of_continuous fun z hz ↦
      (analyticAt_epG (γ := γ) (y₀ := z.1) (ω₀ := z.2.2)
        (lt_of_lt_of_le (by positivity) hz.2.1.1)).continuousAt.continuousWithinAt
  obtain ⟨rG, hrG_pos, hrG⟩ := Metric.uniformContinuousOn_iff.mp hG_uc (3 * η / 4) (by positivity)
  let r₀ : ℝ := min (y₀ / 2) (min (1 / (2 * M)) (min (M / 2) rG))
  have hr₀_pos : 0 < r₀ :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) hrG_pos))
  have hr₀_inv : r₀ ≤ 1 / (2 * M) := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_M : r₀ ≤ M / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₀_G : r₀ ≤ rG :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨δ, hδ_mem, hδ_le_half, hZ_ex⟩ :=
    exists_uniform_delta_autonomous (γ := γ) hy₀ hM hη hr₀_pos
  refine ⟨δ, hδ_mem, fun ρ_bar ω_bar hρ_bar h_sum hG_bar ↦ ?_⟩
  let w : ℝ × ℝ × ℝ := (y₀, ρ_bar, ω_bar)
  have hw_B : w ∈ B :=
    ⟨⟨by linarith, by linarith⟩,
      ⟨(one_div_le_one_div_of_le hM (by linarith)).trans hρ_bar,
        by linarith [(le_abs_self ρ_bar).trans (le_add_of_nonneg_right (abs_nonneg ω_bar))]⟩,
      ⟨by linarith [(neg_le_abs ω_bar).trans (le_add_of_nonneg_left (abs_nonneg ρ_bar))],
        by linarith [(le_abs_self ω_bar).trans (le_add_of_nonneg_left (abs_nonneg ρ_bar))]⟩⟩
  obtain ⟨Z, hZy₀, hZ_ode, hZ_dist⟩ := hZ_ex w ⟨hw_B, rfl, hρ_bar, h_sum, hG_bar⟩
  have hy₀_Icc : y₀ ∈ Set.Icc (y₀ - δ) (y₀ + δ) := ⟨by linarith [hδ_mem.1], by linarith [hδ_mem.1]⟩
  have hZ_fst : ∀ y ∈ Set.Icc (y₀ - δ) (y₀ + δ), (Z y).1 = y := by
    let g : ℝ → ℝ := (fun t ↦ (Z t).1) - id
    have hdiff_zero : ∀ t ∈ Set.Icc (y₀ - δ) (y₀ + δ),
        HasDerivWithinAt g 0 (Set.Icc (y₀ - δ) (y₀ + δ)) t := fun t ht ↦ by
      simpa [g] using
        (hasDerivWithinAt_fst_of_prod (hZ_ode t ht)).sub (hasDerivWithinAt_id t _)
    have hud := uniqueDiffOn_Icc (show y₀ - δ < y₀ + δ by linarith [hδ_mem.1])
    intro y hy
    have heq : g y = g y₀ :=
      Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (y₀ - δ) (y₀ + δ))
        (fun t ht ↦ (hdiff_zero t ht).differentiableWithinAt)
        (fun t ht ↦ by simpa using (hdiff_zero t ht).hasFDerivWithinAt.fderivWithin (hud t ht))
        hy hy₀_Icc
    have hy₀_zero : g y₀ = 0 := by change (Z y₀).1 - y₀ = 0; rw [hZy₀]; simp [w]
    linarith [show (Z y).1 - y = 0 from heq.trans hy₀_zero]
  let ρ : ℝ → ℝ := fun y ↦ (Z y).2.1
  let ω : ℝ → ℝ := fun y ↦ (Z y).2.2
  have hρ_y₀ : ρ y₀ = ρ_bar := by simp [ρ, hZy₀, w]
  have hω_y₀ : ω y₀ = ω_bar := by simp [ω, hZy₀, w]
  have hZ_eq : ∀ y ∈ Set.Icc (y₀ - δ) (y₀ + δ), Z y = (y, ρ y, ω y) :=
    fun y hy ↦ Prod.ext (hZ_fst y hy) rfl
  have hbounds : ∀ y ∈ Set.Icc (y₀ - δ) (y₀ + δ),
      y ≠ 0 ∧ 1 / (2 * M) ≤ ρ y ∧ |ρ y| + |ω y| ≤ 2 * M ∧
      η / 4 ≤ |epG γ y (ρ y) (ω y)| ∧
      (η ≤ epG γ y₀ ρ_bar ω_bar → η / 4 ≤ epG γ y (ρ y) (ω y)) ∧
      (epG γ y₀ ρ_bar ω_bar ≤ -η → epG γ y (ρ y) (ω y) ≤ -η / 4) := by
    intro y hy
    have hy_pos : 0 < y := by linarith [hy.1, hδ_mem.2]
    have hdist : dist (y, ρ y, ω y) w < r₀ := by rw [← hZ_eq y hy]; exact hZ_dist y hy
    have hd_snd : dist (ρ y, ω y) (ρ_bar, ω_bar) < r₀ := lt_of_le_of_lt (le_max_right _ _) hdist
    have hd_ρ : |ρ y - ρ_bar| < r₀ := by
      simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hd_snd
    have hd_ω : |ω y - ω_bar| < r₀ := by
      simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_right _ _) hd_snd
    have hρ_low : 1 / (2 * M) ≤ ρ y := by
      have h1 : ρ_bar - ρ y ≤ |ρ y - ρ_bar| := by rw [abs_sub_comm]; exact le_abs_self _
      have h3 : 1 / M - 1 / (2 * M) = 1 / (2 * M) := by field_simp [hM.ne']; ring
      linarith [hd_ρ.le.trans hr₀_inv]
    have hsum_2M : |ρ y| + |ω y| ≤ 2 * M := by
      have h1 : |ρ y| ≤ |ρ_bar| + |ρ y - ρ_bar| := by
        simpa [add_sub_cancel] using abs_add_le ρ_bar (ρ y - ρ_bar)
      have h2 : |ω y| ≤ |ω_bar| + |ω y - ω_bar| := by
        simpa [add_sub_cancel] using abs_add_le ω_bar (ω y - ω_bar)
      linarith [hd_ρ.le.trans hr₀_M, hd_ω.le.trans hr₀_M]
    have hZy_B : (y, ρ y, ω y) ∈ B :=
      ⟨⟨by linarith [hy.1, hδ_le_half], by linarith [hy.2, hδ_le_half]⟩,
        ⟨hρ_low, (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hsum_2M)⟩,
        ⟨by linarith [(neg_le_abs (ω y)).trans (le_add_of_nonneg_left (abs_nonneg (ρ y)))],
          (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hsum_2M)⟩⟩
    have hG_diff : |epG γ y (ρ y) (ω y) - epG γ y₀ ρ_bar ω_bar| < 3 * η / 4 :=
      hrG (y, ρ y, ω y) hZy_B w hw_B (lt_of_lt_of_le hdist hr₀_G)
    have hG_pos_imp : η ≤ epG γ y₀ ρ_bar ω_bar → η / 4 ≤ epG γ y (ρ y) (ω y) :=
      fun _ ↦ by linarith [(abs_lt.mp hG_diff).1]
    have hG_neg_imp : epG γ y₀ ρ_bar ω_bar ≤ -η → epG γ y (ρ y) (ω y) ≤ -η / 4 :=
      fun _ ↦ by linarith [(abs_lt.mp hG_diff).2]
    have hG_abs : η / 4 ≤ |epG γ y (ρ y) (ω y)| := by
      rcases le_abs.mp hG_bar with hpos | hneg
      · exact (hG_pos_imp hpos).trans (le_abs_self _)
      · exact (by linarith [hG_neg_imp (by linarith)] : η / 4 ≤ -epG γ y (ρ y) (ω y)).trans
          (neg_le_abs _)
    exact ⟨hy_pos.ne', hρ_low, hsum_2M, hG_abs, hG_pos_imp, hG_neg_imp⟩
  have hP_an : ∀ y ∈ Set.Icc (y₀ - δ) (y₀ + δ), AnalyticAt ℝ (epAutonomousVec γ) (Z y) := by
    intro y hy; rcases hbounds y hy with ⟨hy_ne, hρ_low, _, hG_abs, _, _⟩
    rw [hZ_eq y hy]
    exact analyticAt_epAutonomousVec hy_ne (lt_of_lt_of_le (by positivity) hρ_low)
      (fun h0 ↦ by rw [h0, abs_zero] at hG_abs; linarith)
  obtain ⟨ε_ext, _, Z_ext, hZ_ext_an, hZ_ext_eq, _⟩ :=
    ODE.exists_analyticOnNhd_Ioo_sub_add_of_hasDerivWithinAt_Icc
      (show y₀ - δ < y₀ + δ by linarith [hδ_mem.1])
      (fun y hy ↦ (hZ_ode y hy).continuousWithinAt) hZ_ode hP_an
  have hZ_cd : ContDiffOn ℝ 1 Z (Set.Icc (y₀ - δ) (y₀ + δ)) :=
    ((hZ_ext_an.mono fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      |>.contDiffOn_of_completeSpace.of_le le_top).congr hZ_ext_eq.symm
  have hsol : IsEulerPoissonSolOn γ (Set.Icc (y₀ - δ) (y₀ + δ)) ρ ω := by
    rw [isEulerPoissonSolOn_def]
    refine ⟨contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn hZ_cd),
      contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn hZ_cd), fun y hy ↦ ?_⟩
    rcases hbounds y hy with ⟨hy_ne, hρ_low, _, hG_abs, _, _⟩
    have hd := hZ_ode y hy
    rw [hZ_eq y hy, epAutonomousVec_def] at hd
    have hd_snd := hasDerivWithinAt_snd_of_prod hd
    exact ⟨hy_ne, lt_of_lt_of_le (by positivity) hρ_low,
      fun h0 ↦ by rw [h0, abs_zero] at hG_abs; linarith,
      hasDerivWithinAt_fst_of_prod hd_snd, hasDerivWithinAt_snd_of_prod hd_snd⟩
  obtain ⟨hρ_an, hω_an⟩ := analyticOnNhd_of_isEulerPoissonSolOn_isOpen isOpen_Ioo
    (isEulerPoissonSolOn_mono hsol Ioo_subset_Icc_self)
  exact ⟨ρ, ω, hsol, hρ_y₀, hω_y₀, hρ_an, hω_an, fun y hy ↦ (hbounds y hy).2,
    fun _ _ hsol' hρ' hω' ↦ eqOn_of_isEulerPoissonSolOn_Icc hy₀_Icc hsol' hsol
      (hρ'.trans hρ_y₀.symm) (hω'.trans hω_y₀.symm)⟩

end PicardStep

/-! ### 3. Flow Derivative and Weighted Invariant Identities -/

section FlowIdentities

/-- Algebraic invariance identity: for $\rho \neq 0$,
$\overline{\mathcal{G}}(y, \rho, \omega) = \frac{4 - 3\gamma - 3\omega}{y} -
\frac{\omega}{\rho}\overline{\mathcal{F}}(y, \rho, \omega)$. -/
theorem epOmegaRHS_eq_sub_div_mul_epRhoRHS {γ y ρ ω : ℝ} (hρ : ρ ≠ 0) :
    epOmegaRHS γ y ρ ω = (4 - 3 * γ - 3 * ω) / y - (ω / ρ) * epRhoRHS γ y ρ ω := by
  rw [epOmegaRHS_def, epRhoRHS_def]
  have h : (ω / ρ) * (y * ρ * epH γ ρ ω / epG γ y ρ ω) =
      y * ω * epH γ ρ ω / epG γ y ρ ω := by
    calc
      (ω / ρ) * (y * ρ * epH γ ρ ω / epG γ y ρ ω)
        = (ω * (y * ρ * epH γ ρ ω) / ρ) / epG γ y ρ ω := by ring
      _ = y * ω * epH γ ρ ω / epG γ y ρ ω := by congr 1; field_simp [hρ]
  rw [h]

/-- Flow derivative invariance identity for $\omega$ within $S$. -/
theorem hasDerivWithinAt_omega_invariance1 {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hy : y ∈ S) :
    HasDerivWithinAt ω
      ((4 - 3 * γ - 3 * ω y) / y - (ω y / ρ y) * epRhoRHS γ y (ρ y) (ω y)) S y := by
  rw [isEulerPoissonSolOn_def] at hsol
  rcases hsol.2.2 y hy with ⟨_, hρpos, _, _, hdω⟩
  rwa [← epOmegaRHS_eq_sub_div_mul_epRhoRHS hρpos.ne']

/-- Two-sided derivative form of `hasDerivWithinAt_omega_invariance1` when
$S \in \mathcal{N}(y)$. -/
theorem hasDerivAt_omega_invariance1 {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y) :
    HasDerivAt ω ((4 - 3 * γ - 3 * ω y) / y - (ω y / ρ y) * deriv ρ y) y := by
  obtain ⟨hdρ, _⟩ := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol hS
  rw [hdρ.deriv]
  exact (hasDerivWithinAt_omega_invariance1 hsol (mem_of_mem_nhds hS)).hasDerivAt hS

/-- Momentum product derivative identity:
$(\rho \omega)' = \frac{4 - 3\gamma - 3\omega}{y} \rho$ within $S$. -/
theorem hasDerivWithinAt_rho_mul_omega {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hy : y ∈ S) :
    HasDerivWithinAt (fun z ↦ ρ z * ω z) ((4 - 3 * γ - 3 * ω y) / y * ρ y) S y := by
  rw [isEulerPoissonSolOn_def] at hsol
  rcases hsol.2.2 y hy with ⟨_, hρpos, _, hdρ, hdω⟩
  refine (hdρ.fun_mul hdω).congr_deriv ?_
  rw [epOmegaRHS_eq_sub_div_mul_epRhoRHS hρpos.ne']
  have hcancel : ρ y * (ω y / ρ y) = ω y := mul_div_cancel₀ _ hρpos.ne'
  calc
    epRhoRHS γ y (ρ y) (ω y) * ω y +
        ρ y * ((4 - 3 * γ - 3 * ω y) / y - ω y / ρ y * epRhoRHS γ y (ρ y) (ω y))
      = (4 - 3 * γ - 3 * ω y) / y * ρ y +
          (ω y - ρ y * (ω y / ρ y)) * epRhoRHS γ y (ρ y) (ω y) := by ring
    _ = (4 - 3 * γ - 3 * ω y) / y * ρ y := by rw [hcancel, sub_self, zero_mul, add_zero]

/-- Two-sided derivative form of `hasDerivWithinAt_rho_mul_omega`. -/
theorem hasDerivAt_rho_mul_omega {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y) :
    HasDerivAt (fun z ↦ ρ z * ω z) ((4 - 3 * γ - 3 * ω y) / y * ρ y) y :=
  (hasDerivWithinAt_rho_mul_omega hsol (mem_of_mem_nhds hS)).hasDerivAt hS

/-- Cubic-weighted mass-flux identity:
$(z^3 \rho(z) \omega(z))' = (4 - 3\gamma) y^2 \rho(y)$ within $S$. -/
theorem hasDerivWithinAt_cube_mul_rho_mul_omega {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hy : y ∈ S) :
    HasDerivWithinAt (fun z ↦ z ^ 3 * ρ z * ω z) ((4 - 3 * γ) * y ^ 2 * ρ y) S y := by
  have hd_prod := hasDerivWithinAt_rho_mul_omega hsol hy
  rw [isEulerPoissonSolOn_def] at hsol
  rcases hsol.2.2 y hy with ⟨hy_ne, _, _, _, _⟩
  have hd := ((hasDerivWithinAt_pow 3 y (s := S)).fun_mul hd_prod).congr
    (fun _ _ ↦ mul_assoc _ _ _) (mul_assoc _ _ _)
  refine hd.congr_deriv ?_
  field_simp [hy_ne]; ring

/-- Two-sided derivative form of `hasDerivWithinAt_cube_mul_rho_mul_omega`. -/
theorem hasDerivAt_cube_mul_rho_mul_omega {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y) :
    HasDerivAt (fun z ↦ z ^ 3 * ρ z * ω z) ((4 - 3 * γ) * y ^ 2 * ρ y) y :=
  (hasDerivWithinAt_cube_mul_rho_mul_omega hsol (mem_of_mem_nhds hS)).hasDerivAt hS

private lemma hasDerivWithinAt_weight_rpow {γ y : ℝ} (S : Set ℝ) (hy0 : 0 < y) :
    HasDerivWithinAt (fun z : ℝ ↦ z ^ (2 / (2 - γ)))
      (2 / (2 - γ) * y ^ (2 / (2 - γ)) / y) S y := by
  refine ((Real.hasDerivAt_rpow_const (p := 2 / (2 - γ))
    (Or.inl hy0.ne')).hasDerivWithinAt).congr_deriv ?_
  rw [Real.rpow_sub_one hy0.ne']; ring

/-- Weighted density derivative identity:
$(z^{2/(2 - \gamma)} \rho(z))' = y^{2/(2 - \gamma)} (\rho'(y) + \frac{2}{(2 - \gamma) y} \rho(y))$
within $S$ for $y > 0$. -/
theorem hasDerivWithinAt_weighted_rho {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hy : y ∈ S) (hy0 : 0 < y) :
    HasDerivWithinAt (fun z ↦ z ^ (2 / (2 - γ)) * ρ z)
      (y ^ (2 / (2 - γ)) * (epRhoRHS γ y (ρ y) (ω y) + 2 / ((2 - γ) * y) * ρ y)) S y := by
  rw [isEulerPoissonSolOn_def] at hsol
  rcases hsol.2.2 y hy with ⟨_, _, _, hdρ, _⟩
  refine ((hasDerivWithinAt_weight_rpow S hy0).fun_mul hdρ).congr_deriv ?_
  rw [← div_div (2 : ℝ) (2 - γ) y]; ring

/-- Two-sided derivative form of `hasDerivWithinAt_weighted_rho`. -/
theorem hasDerivAt_weighted_rho {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y) (hy0 : 0 < y) :
    HasDerivAt (fun z ↦ z ^ (2 / (2 - γ)) * ρ z)
      (y ^ (2 / (2 - γ)) * (deriv ρ y + 2 / ((2 - γ) * y) * ρ y)) y := by
  obtain ⟨hdρ, _⟩ := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol hS
  rw [hdρ.deriv]
  exact (hasDerivWithinAt_weighted_rho hsol (mem_of_mem_nhds hS) hy0).hasDerivAt hS

/-- Weighted momentum identity:
$(z^{2/(2 - \gamma)} \rho(z) \omega(z))' =
y^{2/(2 - \gamma)} \frac{\rho(y)}{y} (4 - 3\gamma) \bigl(1 - \frac{\omega(y)}{2 - \gamma}\bigr)$
within $S$ for $y > 0$ and $\gamma \neq 2$. -/
theorem hasDerivWithinAt_weighted_rho_mul_omega {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ : γ ≠ 2) (hsol : IsEulerPoissonSolOn γ S ρ ω) (hy : y ∈ S) (hy0 : 0 < y) :
    HasDerivWithinAt (fun z ↦ z ^ (2 / (2 - γ)) * ρ z * ω z)
      (y ^ (2 / (2 - γ)) * (ρ y / y) * (4 - 3 * γ) * (1 - ω y / (2 - γ))) S y := by
  have h2g : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hd_prod := hasDerivWithinAt_rho_mul_omega hsol hy
  refine (((hasDerivWithinAt_weight_rpow (γ := γ) S hy0).fun_mul hd_prod).congr
    (fun _ _ ↦ mul_assoc _ _ _) (mul_assoc _ _ _)).congr_deriv ?_
  field_simp [hy0.ne', h2g]; ring

/-- Two-sided derivative form of `hasDerivWithinAt_weighted_rho_mul_omega`. -/
theorem hasDerivAt_weighted_rho_mul_omega {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ : γ ≠ 2) (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y) (hy0 : 0 < y) :
    HasDerivAt (fun z ↦ z ^ (2 / (2 - γ)) * ρ z * ω z)
      (y ^ (2 / (2 - γ)) * (ρ y / y) * (4 - 3 * γ) * (1 - ω y / (2 - γ))) y :=
  (hasDerivWithinAt_weighted_rho_mul_omega hγ hsol (mem_of_mem_nhds hS) hy0).hasDerivAt hS

/-- Weighted relative-velocity identity:
$(z^{2/(2 - \gamma)} \omega(z))' =
y^{2/(2 - \gamma)} \bigl(\frac{(4 - 3\gamma)(1 - \omega(y)/(2 - \gamma))}{y} -
\frac{\omega(y)}{\rho(y)} \rho'(y)\bigr)$ within $S$ for $y > 0$ and $\gamma \neq 2$. -/
theorem hasDerivWithinAt_weighted_omega {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ : γ ≠ 2) (hsol : IsEulerPoissonSolOn γ S ρ ω) (hy : y ∈ S) (hy0 : 0 < y) :
    HasDerivWithinAt (fun z ↦ z ^ (2 / (2 - γ)) * ω z)
      (y ^ (2 / (2 - γ)) * ((4 - 3 * γ) * (1 - ω y / (2 - γ)) / y -
        (ω y / ρ y) * epRhoRHS γ y (ρ y) (ω y))) S y := by
  have h2g : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hdω := hasDerivWithinAt_omega_invariance1 hsol hy
  rw [isEulerPoissonSolOn_def] at hsol
  rcases hsol.2.2 y hy with ⟨_, hρpos, _, _, _⟩
  refine ((hasDerivWithinAt_weight_rpow S hy0).fun_mul hdω).congr_deriv ?_
  field_simp [hy0.ne', h2g, hρpos.ne']; ring

/-- Two-sided derivative form of `hasDerivWithinAt_weighted_omega`. -/
theorem hasDerivAt_weighted_omega {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ : γ ≠ 2) (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y) (hy0 : 0 < y) :
    HasDerivAt (fun z ↦ z ^ (2 / (2 - γ)) * ω z)
      (y ^ (2 / (2 - γ)) * ((4 - 3 * γ) * (1 - ω y / (2 - γ)) / y -
        (ω y / ρ y) * deriv ρ y)) y := by
  obtain ⟨hdρ, _⟩ := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol hS
  rw [hdρ.deriv]
  exact (hasDerivWithinAt_weighted_omega hγ hsol (mem_of_mem_nhds hS) hy0).hasDerivAt hS

/-- Weighted squared-velocity identity:
$(z^{2/(2 - \gamma)} \omega(z)^2)' = y^{2/(2 - \gamma)}
\bigl(2\omega \frac{(4 - 3\gamma)(1 - \omega/(2 - \gamma))}{y} -
\frac{2}{2 - \gamma}\frac{\omega^2}{y} - 2\frac{\omega^2}{\rho}\rho'\bigr)$ within $S$. -/
theorem hasDerivWithinAt_weighted_omega_sq {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ : γ ≠ 2) (hsol : IsEulerPoissonSolOn γ S ρ ω) (hy : y ∈ S) (hy0 : 0 < y) :
    HasDerivWithinAt (fun z ↦ z ^ (2 / (2 - γ)) * ω z ^ 2)
      (y ^ (2 / (2 - γ)) * (2 * ω y * ((4 - 3 * γ) * (1 - ω y / (2 - γ)) / y) -
        2 / (2 - γ) * (ω y ^ 2 / y) -
        2 * (ω y ^ 2 / ρ y) * epRhoRHS γ y (ρ y) (ω y))) S y := by
  have h2g : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hdω := hasDerivWithinAt_omega_invariance1 hsol hy
  rw [isEulerPoissonSolOn_def] at hsol
  rcases hsol.2.2 y hy with ⟨_, hρpos, _, _, _⟩
  have hd_sq := (hdω.fun_mul hdω).congr (fun _ _ ↦ sq _) (sq _)
  refine ((hasDerivWithinAt_weight_rpow S hy0).fun_mul hd_sq).congr_deriv ?_
  field_simp [hy0.ne', h2g, hρpos.ne']; ring

/-- Two-sided derivative form of `hasDerivWithinAt_weighted_omega_sq`. -/
theorem hasDerivAt_weighted_omega_sq {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ : γ ≠ 2) (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y) (hy0 : 0 < y) :
    HasDerivAt (fun z ↦ z ^ (2 / (2 - γ)) * ω z ^ 2)
      (y ^ (2 / (2 - γ)) * (2 * ω y * ((4 - 3 * γ) * (1 - ω y / (2 - γ)) / y) -
        2 / (2 - γ) * (ω y ^ 2 / y) - 2 * (ω y ^ 2 / ρ y) * deriv ρ y)) y := by
  obtain ⟨hdρ, _⟩ := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol hS
  rw [hdρ.deriv]
  exact (hasDerivWithinAt_weighted_omega_sq hγ hsol (mem_of_mem_nhds hS) hy0).hasDerivAt hS

/-- Exact derivative identity for $2 - \gamma - \omega(z)$ along any non-sonic trajectory when
$\gamma \neq 2$. -/
theorem hasDerivWithinAt_two_sub_gamma_sub_omega {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ : γ ≠ 2) (hsol : IsEulerPoissonSolOn γ S ρ ω) (hy : y ∈ S) :
    HasDerivWithinAt (fun z ↦ 2 - γ - ω z)
      (-((4 - 3 * γ) / (2 - γ) * (2 - γ - ω y)) / y +
        (ω y / y) * ((γ - 1) * y ^ 2 * (2 * ω y / (2 - γ) + 1) / epG γ y (ρ y) (ω y)) *
          (2 - γ - ω y) -
        (ω y / y) * ((4 * π * y ^ 2 * ρ y * ω y / (4 - 3 * γ) -
          2 / (2 - γ) * γ * ρ y ^ (γ - 1)) / epG γ y (ρ y) (ω y))) S y := by
  have h2g : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  rw [isEulerPoissonSolOn_def] at hsol
  rcases hsol.2.2 y hy with ⟨hy_ne, _, hG_ne, _, hdω⟩
  refine ((hasDerivWithinAt_const y S (2 - γ)).fun_sub hdω).congr_deriv ?_
  have hrew : 4 * π * y ^ 2 * ρ y * ω y / (4 - 3 * γ) =
      (4 * π / (4 - 3 * γ)) * (y ^ 2 * ρ y * ω y) := by ring
  have hR : 2 / (2 - γ) * γ * ρ y ^ (γ - 1) =
      2 / (2 - γ) * (epG γ y (ρ y) (ω y) + y ^ 2 * ω y ^ 2) := by rw [epG_def]; ring
  rw [zero_sub, hrew, hR, epOmegaRHS_def, epH_def]
  set κ : ℝ := 4 * π / (4 - 3 * γ)
  field_simp [h2g, hy_ne, hG_ne]; ring

/-- Two-sided derivative form of `hasDerivWithinAt_two_sub_gamma_sub_omega`. -/
theorem hasDerivAt_two_sub_gamma_sub_omega {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ : γ ≠ 2) (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y) :
    HasDerivAt (fun z ↦ 2 - γ - ω z)
      (-((4 - 3 * γ) / (2 - γ) * (2 - γ - ω y)) / y +
        (ω y / y) * ((γ - 1) * y ^ 2 * (2 * ω y / (2 - γ) + 1) / epG γ y (ρ y) (ω y)) *
          (2 - γ - ω y) -
        (ω y / y) * ((4 * π * y ^ 2 * ρ y * ω y / (4 - 3 * γ) -
          2 / (2 - γ) * γ * ρ y ^ (γ - 1)) / epG γ y (ρ y) (ω y))) y :=
  (hasDerivWithinAt_two_sub_gamma_sub_omega hγ hsol (mem_of_mem_nhds hS)).hasDerivAt hS

/-- Derivative of $z \mapsto h(\rho(z), \omega(z))$ along a non-sonic trajectory. -/
theorem hasDerivWithinAt_epH {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hy : y ∈ S) :
    HasDerivWithinAt (fun z ↦ epH γ (ρ z) (ω z))
      ((4 * ω y + (γ - 1) - 4 * π / (4 - 3 * γ) * ρ y) * epOmegaRHS γ y (ρ y) (ω y) -
        4 * π / (4 - 3 * γ) * ω y * epRhoRHS γ y (ρ y) (ω y)) S y := by
  rw [isEulerPoissonSolOn_def] at hsol
  rcases hsol.2.2 y hy with ⟨_, _, _, hdρ, hdω⟩
  have hd_sq := ((hdω.fun_mul hdω).congr (fun _ _ ↦ sq _) (sq _)).const_mul 2
  have hd_prod := (hdρ.const_mul (4 * π / (4 - 3 * γ))).fun_mul hdω
  have hd_all := (((hd_sq.fun_add (hdω.const_mul (γ - 1))).add_const
    ((γ - 1) * (2 - γ))).fun_sub hd_prod)
  exact (hd_all.congr (fun z _ ↦ epH_def γ (ρ z) (ω z))
    (epH_def γ (ρ y) (ω y))).congr_deriv (by ring)

/-- Two-sided derivative form of `hasDerivWithinAt_epH`. -/
theorem hasDerivAt_epH {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y) :
    HasDerivAt (fun z ↦ epH γ (ρ z) (ω z))
      ((4 * ω y + (γ - 1) - 4 * π / (4 - 3 * γ) * ρ y) * epOmegaRHS γ y (ρ y) (ω y) -
        4 * π / (4 - 3 * γ) * ω y * epRhoRHS γ y (ρ y) (ω y)) y :=
  (hasDerivWithinAt_epH hsol (mem_of_mem_nhds hS)).hasDerivAt hS

/-- Expanded quotient form of $h'(y)$ along a non-sonic trajectory when $\omega(y) \neq 0$. -/
theorem hasDerivWithinAt_epH_expanded {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hy : y ∈ S) (hω : ω y ≠ 0) :
    HasDerivWithinAt (fun z ↦ epH γ (ρ z) (ω z))
      ((2 * ω y ^ 2 - (γ - 1) * (2 - γ) + epH γ (ρ y) (ω y)) *
        ((4 - 3 * γ - 3 * ω y) / (y * ω y)) -
        y * epH γ (ρ y) (ω y) * (4 * ω y ^ 2 + (γ - 1) * ω y) / epG γ y (ρ y) (ω y)) S y := by
  have hd := hasDerivWithinAt_epH hsol hy
  rw [isEulerPoissonSolOn_def] at hsol
  rcases hsol.2.2 y hy with ⟨hy_ne, _, hG_ne, _, _⟩
  refine hd.congr_deriv ?_
  rw [epRhoRHS_def, epOmegaRHS_def]
  set c : ℝ := 4 * π / (4 - 3 * γ)
  have hc : c * ρ y = (2 * ω y ^ 2 + (γ - 1) * ω y + (γ - 1) * (2 - γ) - epH γ (ρ y) (ω y)) /
      ω y := by rw [eq_div_iff hω, epH_def]; ring
  rw [show c * ω y * (y * ρ y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)) =
    (c * ρ y) * (y * ω y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)) by ring, hc]
  field_simp [hy_ne, hω, hG_ne]; ring

/-- Two-sided derivative form of `hasDerivWithinAt_epH_expanded`. -/
theorem hasDerivAt_epH_expanded {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y) (hω : ω y ≠ 0) :
    HasDerivAt (fun z ↦ epH γ (ρ z) (ω z))
      ((2 * ω y ^ 2 - (γ - 1) * (2 - γ) + epH γ (ρ y) (ω y)) *
        ((4 - 3 * γ - 3 * ω y) / (y * ω y)) -
        y * epH γ (ρ y) (ω y) * (4 * ω y ^ 2 + (γ - 1) * ω y) / epG γ y (ρ y) (ω y)) y :=
  (hasDerivWithinAt_epH_expanded hsol (mem_of_mem_nhds hS) hω).hasDerivAt hS

/-- Derivative of $z \mapsto G(z, \rho(z), \omega(z))$ along a non-sonic trajectory. -/
theorem hasDerivWithinAt_epG {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hy : y ∈ S) :
    HasDerivWithinAt (fun z ↦ epG γ z (ρ z) (ω z))
      (γ * (γ - 1) * ρ y ^ (γ - 1) * (y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)) -
        2 * y * ω y ^ 2 - 2 * y ^ 2 * ω y * epOmegaRHS γ y (ρ y) (ω y)) S y := by
  rw [isEulerPoissonSolOn_def] at hsol
  rcases hsol.2.2 y hy with ⟨_, hρpos, _, hdρ, hdω⟩
  have hd_rpow := ((Real.hasDerivAt_rpow_const (p := γ - 1)
    (Or.inl hρpos.ne')).comp_hasDerivWithinAt y hdρ).const_mul γ
  have hd_ω2 := (hdω.fun_mul hdω).congr (fun _ _ ↦ sq _) (sq _)
  have hd_all := (hd_rpow.fun_sub ((hasDerivWithinAt_pow 2 y (s := S)).fun_mul hd_ω2)).congr
    (fun z _ ↦ epG_def γ z (ρ z) (ω z)) (epG_def γ y (ρ y) (ω y))
  refine hd_all.congr_deriv ?_
  rw [Real.rpow_sub_one hρpos.ne' (γ - 1), epRhoRHS_def]
  field_simp [hρpos.ne']; ring

/-- Two-sided derivative form of `hasDerivWithinAt_epG`. -/
theorem hasDerivAt_epG {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y) :
    HasDerivAt (fun z ↦ epG γ z (ρ z) (ω z))
      (γ * (γ - 1) * ρ y ^ (γ - 1) * (y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)) -
        2 * y * ω y ^ 2 - 2 * y ^ 2 * ω y * epOmegaRHS γ y (ρ y) (ω y)) y :=
  (hasDerivWithinAt_epG hsol (mem_of_mem_nhds hS)).hasDerivAt hS

/-- Auxiliary far-field density comparison function
$f(y) = \frac{4\pi}{\gamma(4 - 3\gamma)} y^2 \omega \rho^{2 - \gamma} - \frac{2}{2 - \gamma}$. -/
def farFieldCompF (γ y ρ ω : ℝ) : ℝ :=
  4 * π / (γ * (4 - 3 * γ)) * y ^ 2 * ω * ρ ^ (2 - γ) - 2 / (2 - γ)

theorem farFieldCompF_def (γ y ρ ω : ℝ) :
    farFieldCompF γ y ρ ω = 4 * π / (γ * (4 - 3 * γ)) * y ^ 2 * ω * ρ ^ (2 - γ) - 2 / (2 - γ) :=
  rfl

@[simp, grind =]
theorem farFieldCompF_zero_y (γ ρ ω : ℝ) : farFieldCompF γ 0 ρ ω = -(2 / (2 - γ)) := by
  simp [farFieldCompF_def]

@[simp, grind =]
theorem farFieldCompF_zero_omega (γ y ρ : ℝ) : farFieldCompF γ y ρ 0 = -(2 / (2 - γ)) := by
  simp [farFieldCompF_def]

/-- `farFieldCompF` vanishes identically along the explicit far-field solution
$(\rho_f(y), \omega_f)$ on $(0, \infty)$ for $\gamma \in (1, 4/3)$. -/
@[simp, grind =]
theorem farFieldCompF_farField {γ y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hy : 0 < y) :
    farFieldCompF γ y (farFieldRho γ y) (farFieldOmega γ) = 0 := by
  have h2g : 0 < 2 - γ := by linarith
  have h43 : 0 < 4 - 3 * γ := by linarith
  have h43' : 4 - γ * 3 ≠ 0 := by linarith
  have hγpos : 0 < γ := by linarith
  have hA : 0 < γ * (4 - 3 * γ) / (2 * π * (2 - γ) ^ 2) := by positivity
  have hkpos : 0 < farFieldKappa γ := farFieldKappa_pos hγ1 hγ2
  have hkpow : farFieldKappa γ ^ (2 - γ) = γ * (4 - 3 * γ) / (2 * π * (2 - γ) ^ 2) := by
    rw [farFieldKappa_def, ← Real.rpow_mul hA.le, one_div_mul_cancel h2g.ne', Real.rpow_one]
  have hypow : (y ^ (-2 / (2 - γ))) ^ (2 - γ) = (y ^ 2)⁻¹ := by
    rw [← Real.rpow_mul hy.le, div_mul_cancel₀ _ h2g.ne',
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy.le, Real.rpow_natCast]
  rw [farFieldCompF_def, farFieldRho_def, farFieldOmega_def,
    Real.mul_rpow hkpos.le (Real.rpow_nonneg hy.le _), hkpow, hypow]
  field_simp [hγpos.ne', h43.ne', h43', h2g.ne', hy.ne', Real.pi_ne_zero]; ring

/-- Exact evolution equation for `farFieldCompF` along any non-sonic Euler-Poisson trajectory for
$\gamma \in (1, 4/3)$. -/
theorem hasDerivWithinAt_farFieldCompF {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hsol : IsEulerPoissonSolOn γ S ρ ω) (hy : y ∈ S) :
    HasDerivWithinAt (fun z ↦ farFieldCompF γ z (ρ z) (ω z))
      (4 * π / (γ * (4 - 3 * γ)) * y * ρ y ^ (2 - γ) *
        (farFieldCompF γ y (ρ y) (ω y) * (γ - 1) *
          (2 - γ + y ^ 2 * ω y ^ 3 / epG γ y (ρ y) (ω y)) +
        (2 - γ - ω y) * (1 -
          (γ - 1) * (4 * π / (γ * (4 - 3 * γ)) * y ^ 2 * ω y * ρ y ^ (2 - γ)) -
          (γ - 1) * (y ^ 2 * ω y * (γ - 1) * (2 * ω y / (2 - γ) + 1) /
            epG γ y (ρ y) (ω y))))) S y := by
  have hγ0 : γ ≠ 0 := by linarith
  have h43 : 4 - 3 * γ ≠ 0 := by linarith
  have h43' : 4 - γ * 3 ≠ 0 := by linarith
  have h2g : 2 - γ ≠ 0 := by linarith
  rw [isEulerPoissonSolOn_def] at hsol
  rcases hsol.2.2 y hy with ⟨hy_ne, hρpos, hG_ne, hdρ, hdω⟩
  have hd_rpow : HasDerivWithinAt (fun z ↦ ρ z ^ (2 - γ))
      ((2 - γ) * ρ y ^ (2 - γ - 1) * epRhoRHS γ y (ρ y) (ω y)) S y :=
    (Real.hasDerivAt_rpow_const (p := 2 - γ) (Or.inl hρpos.ne')).comp_hasDerivWithinAt y hdρ
  have hd_term := (((((hasDerivWithinAt_pow 2 y (s := S)).const_mul
    (4 * π / (γ * (4 - 3 * γ)))).fun_mul hdω).fun_mul hd_rpow).sub_const (2 / (2 - γ)))
  have hd_f := hd_term.congr (fun z _ ↦ farFieldCompF_def γ z (ρ z) (ω z))
    (farFieldCompF_def γ y (ρ y) (ω y))
  refine hd_f.congr_deriv ?_
  have hrpow_sub : ρ y ^ (2 - γ - 1) = ρ y ^ (2 - γ) / ρ y := Real.rpow_sub_one hρpos.ne' (2 - γ)
  have hρ_eq : ρ y = ρ y ^ (2 - γ) * ρ y ^ (γ - 1) := by
    rw [← Real.rpow_add hρpos, show 2 - γ + (γ - 1) = 1 by ring, Real.rpow_one]
  rw [hrpow_sub, epRhoRHS_def, epOmegaRHS_def, farFieldCompF_def, epH_def]
  set G_val : ℝ := epG γ y (ρ y) (ω y)
  set S_pow : ℝ := ρ y ^ (2 - γ)
  set R_pow : ℝ := ρ y ^ (γ - 1)
  have hS_ne : S_pow ≠ 0 := (Real.rpow_pos_of_pos hρpos _).ne'
  have hR_ne : R_pow ≠ 0 := (Real.rpow_pos_of_pos hρpos _).ne'
  have hG_val_eq : G_val = γ * R_pow - y ^ 2 * ω y ^ 2 := epG_def _ _ _ _
  rw [show ρ y = S_pow * R_pow from hρ_eq]
  field_simp [hγ0, h43, h43', h2g, hy_ne, hG_ne, hS_ne, hR_ne, Real.pi_ne_zero]
  rw [hG_val_eq]; ring

/-- Two-sided derivative form of `hasDerivWithinAt_farFieldCompF`. -/
theorem hasDerivAt_farFieldCompF {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y) :
    HasDerivAt (fun z ↦ farFieldCompF γ z (ρ z) (ω z))
      (4 * π / (γ * (4 - 3 * γ)) * y * ρ y ^ (2 - γ) *
        (farFieldCompF γ y (ρ y) (ω y) * (γ - 1) *
          (2 - γ + y ^ 2 * ω y ^ 3 / epG γ y (ρ y) (ω y)) +
        (2 - γ - ω y) * (1 -
          (γ - 1) * (4 * π / (γ * (4 - 3 * γ)) * y ^ 2 * ω y * ρ y ^ (2 - γ)) -
          (γ - 1) * (y ^ 2 * ω y * (γ - 1) * (2 * ω y / (2 - γ) + 1) /
            epG γ y (ρ y) (ω y))))) y :=
  (hasDerivWithinAt_farFieldCompF hγ1 hγ2 hsol (mem_of_mem_nhds hS)).hasDerivAt hS

end FlowIdentities

/-! ### 4. Critical-Point Second and Third Derivative Sign Theorems for $\omega$ -/

section CriticalPoints

private lemma smooth_jets_of_isOpen {γ : ℝ} {U : Set ℝ} {ρ ω : ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsEulerPoissonSolOn γ U ρ ω) {y : ℝ} (hy : y ∈ U) :
    HasDerivAt ρ (deriv ρ y) y ∧ HasDerivAt (deriv ρ) (deriv (deriv ρ) y) y ∧
      HasDerivAt ω (deriv ω y) y ∧ HasDerivAt (deriv ω) (deriv (deriv ω) y) y ∧
      HasDerivAt (deriv (deriv ω)) (deriv (deriv (deriv ω)) y) y := by
  obtain ⟨hρ_top, hω_top⟩ := contDiffOn_of_isEulerPoissonSolOn_isOpen hU hsol
  have hρ0 := (contDiffOn_infty_iff_deriv_of_isOpen hU).mp (hρ_top.of_le le_top)
  have hρ1 := (contDiffOn_infty_iff_deriv_of_isOpen hU).mp hρ0.2
  have hω0 := (contDiffOn_infty_iff_deriv_of_isOpen hU).mp (hω_top.of_le le_top)
  have hω1 := (contDiffOn_infty_iff_deriv_of_isOpen hU).mp hω0.2
  have hω2 := (contDiffOn_infty_iff_deriv_of_isOpen hU).mp hω1.2
  have hmem := hU.mem_nhds hy
  exact ⟨(hρ0.1 y hy).differentiableAt hmem |>.hasDerivAt,
    (hρ1.1 y hy).differentiableAt hmem |>.hasDerivAt,
    (hω0.1 y hy).differentiableAt hmem |>.hasDerivAt,
    (hω1.1 y hy).differentiableAt hmem |>.hasDerivAt,
    (hω2.1 y hy).differentiableAt hmem |>.hasDerivAt⟩

/-- Exact factored representation of $\omega''(y_0)$ at any critical point $\omega'(y_0) = 0$ of a
non-sonic Euler-Poisson solution on an open set $U \subseteq \mathbb{R}$ when $\omega(y_0) \neq 0$:
$$\omega''(y_0) = \frac{(4 - 3\gamma - 3\omega(y_0))(2 - \gamma - \omega(y_0))
\bigl(-(4 - 3\gamma) G(y_0) + y_0^2 \omega(y_0)(\gamma - 1)(3\omega(y_0) + 1)\bigr)}
{y_0^2 \omega(y_0) G(y_0)}.$$ -/
theorem deriv_deriv_omega_at_critical {γ y₀ : ℝ} {U : Set ℝ} {ρ ω : ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsEulerPoissonSolOn γ U ρ ω)
    (hy₀ : y₀ ∈ U) (hω_ne : ω y₀ ≠ 0) (hdω0 : deriv ω y₀ = 0) :
    deriv (deriv ω) y₀ =
      (4 - 3 * γ - 3 * ω y₀) * (2 - γ - ω y₀) *
        (-(4 - 3 * γ) * epG γ y₀ (ρ y₀) (ω y₀) +
          y₀ ^ 2 * ω y₀ * (γ - 1) * (3 * ω y₀ + 1)) /
        (y₀ ^ 2 * ω y₀ * epG γ y₀ (ρ y₀) (ω y₀)) := by
  have hnhds : U ∈ 𝓝 y₀ := hU.mem_nhds hy₀
  obtain ⟨_, _, hdω, hd2ω, _⟩ := smooth_jets_of_isOpen hU hsol hy₀
  have hsol_def := hsol
  rw [isEulerPoissonSolOn_def] at hsol_def
  rcases hsol_def.2.2 y₀ hy₀ with ⟨hy₀_ne, _, hG₀_ne, _, _⟩
  let Gf : ℝ → ℝ := fun z ↦ epG γ z (ρ z) (ω z)
  let Hf : ℝ → ℝ := fun z ↦ epH γ (ρ z) (ω z)
  have hdG := hasDerivAt_epG hsol hnhds
  have hdH := hasDerivAt_epH hsol hnhds
  have hGom0 : epOmegaRHS γ y₀ (ρ y₀) (ω y₀) = 0 := by
    have ⟨_, hdω_rhs⟩ := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol hnhds
    rw [← hdω_rhs.deriv, hdω0]
  have hcleared_ev :
      (fun z ↦ z * Gf z * deriv ω z) =ᶠ[𝓝 y₀]
        (fun z ↦ (4 - 3 * γ - 3 * ω z) * Gf z - z ^ 2 * ω z * Hf z) := by
    filter_upwards [hnhds] with z hz
    obtain ⟨_, hdω_z⟩ := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (hU.mem_nhds hz)
    rcases hsol_def.2.2 z hz with ⟨hz_ne, _, hGz_ne, _, _⟩
    rw [hdω_z.deriv, ← epOmegaClearedRHS_eq_mul_epOmegaRHS hz_ne hGz_ne, epOmegaClearedRHS_def]
  have hd_lhs : HasDerivAt (fun z ↦ z * Gf z * deriv ω z)
      (y₀ * Gf y₀ * deriv (deriv ω) y₀) y₀ := by
    refine (((hasDerivAt_id' y₀).fun_mul hdG).fun_mul hd2ω).congr_deriv ?_
    rw [hdω0, mul_zero, zero_add]
  have hd_rhs1 : HasDerivAt (fun z ↦ (4 - 3 * γ - 3 * ω z) * Gf z)
      ((4 - 3 * γ - 3 * ω y₀) *
        (γ * (γ - 1) * ρ y₀ ^ (γ - 1) * (y₀ * Hf y₀ / Gf y₀) - 2 * y₀ * ω y₀ ^ 2)) y₀ :=
    (((hasDerivAt_const y₀ (4 - 3 * γ)).fun_sub (hdω.const_mul 3)).fun_mul hdG).congr_deriv
      (by rw [hdω0, hGom0]; ring)
  have hd_rhs2 : HasDerivAt (fun z ↦ z ^ 2 * ω z * Hf z)
      (2 * y₀ * ω y₀ * Hf y₀ +
        y₀ ^ 2 * ω y₀ * (-(4 * π / (4 - 3 * γ) * ω y₀ * epRhoRHS γ y₀ (ρ y₀) (ω y₀)))) y₀ :=
    (((hasDerivAt_pow 2 y₀).fun_mul hdω).fun_mul hdH).congr_deriv (by rw [hdω0, hGom0]; ring)
  have hderiv_eq :=
    hd_lhs.unique ((hd_rhs1.fun_sub hd_rhs2).congr_of_eventuallyEq hcleared_ev)
  have hH_eq : y₀ * ω y₀ * Hf y₀ / Gf y₀ = (4 - 3 * γ - 3 * ω y₀) / y₀ := by
    rw [epOmegaRHS_def] at hGom0; linarith
  have hHf_val : Hf y₀ = (4 - 3 * γ - 3 * ω y₀) * Gf y₀ / (y₀ ^ 2 * ω y₀) := by
    have h1 : y₀ * ω y₀ * Hf y₀ = (4 - 3 * γ - 3 * ω y₀) / y₀ * Gf y₀ :=
      (div_eq_iff hG₀_ne).mp hH_eq
    field_simp [hy₀_ne, hω_ne] at h1 ⊢; linarith
  have hR_val : γ * ρ y₀ ^ (γ - 1) = Gf y₀ + y₀ ^ 2 * ω y₀ ^ 2 := by
    dsimp [Gf]; rw [epG_def]; ring
  have hcρ : (4 * π / (4 - 3 * γ)) * ρ y₀ * ω y₀ =
      2 * ω y₀ ^ 2 + (γ - 1) * ω y₀ + (γ - 1) * (2 - γ) - Hf y₀ := by
    dsimp [Hf]; rw [epH_def]; ring
  rw [epRhoRHS_def] at hderiv_eq
  rw [show -(4 * π / (4 - 3 * γ) * ω y₀ * (y₀ * ρ y₀ * Hf y₀ / Gf y₀)) =
      -(((4 * π / (4 - 3 * γ)) * ρ y₀ * ω y₀) * y₀ * Hf y₀ / Gf y₀) by ring,
    hcρ, show γ * (γ - 1) * ρ y₀ ^ (γ - 1) = (γ - 1) * (γ * ρ y₀ ^ (γ - 1)) by ring,
    hR_val, hHf_val] at hderiv_eq
  apply mul_left_cancel₀ (mul_ne_zero hy₀_ne hG₀_ne)
  rw [hderiv_eq]; dsimp [Gf] at hG₀_ne ⊢
  field_simp [hy₀_ne, hω_ne, hG₀_ne]; ring

/-- At any supersonic critical point $\omega'(y_0) = 0$ with $y_0 > 0$ and
$\omega(y_0) > \frac{4 - 3\gamma}{3}$, one automatically has $h(\rho(y_0), \omega(y_0)) > 0$. -/
theorem epH_pos_of_deriv_omega_eq_zero_of_supersonic {γ y₀ : ℝ} {U : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ2 : γ < 4 / 3) (hU : IsOpen U) (hU_pos : U ⊆ Set.Ioi 0)
    (hsol : IsEulerPoissonSolOn γ U ρ ω) (hy₀ : y₀ ∈ U)
    (hω_low : (4 - 3 * γ) / 3 < ω y₀) (hG_neg : epG γ y₀ (ρ y₀) (ω y₀) < 0)
    (hdω0 : deriv ω y₀ = 0) :
    0 < epH γ (ρ y₀) (ω y₀) := by
  have hy₀_pos : 0 < y₀ := hU_pos hy₀
  have hω_pos : 0 < ω y₀ := lt_trans (by linarith) hω_low
  obtain ⟨_, hdω_rhs⟩ := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (hU.mem_nhds hy₀)
  have hGom0 : epOmegaRHS γ y₀ (ρ y₀) (ω y₀) = 0 := by rw [← hdω_rhs.deriv, hdω0]
  rw [epOmegaRHS_def, sub_eq_zero] at hGom0
  have hneg : y₀ * ω y₀ * epH γ (ρ y₀) (ω y₀) / epG γ y₀ (ρ y₀) (ω y₀) < 0 := by
    rw [← hGom0]; exact div_neg_of_neg_of_pos (by linarith) hy₀_pos
  have hnum_pos : 0 < y₀ * ω y₀ * epH γ (ρ y₀) (ω y₀) := by
    by_contra hle; linarith [div_nonneg_of_nonpos (not_lt.mp hle) hG_neg.le]
  exact (mul_pos_iff_of_pos_left (mul_pos hy₀_pos hω_pos)).mp hnum_pos

/-- **Strict positivity of $\omega''(y_0)$ at supersonic critical points**: if $\gamma \in (1,
4/3)$, $(\rho, \omega)$ is a non-sonic Euler-Poisson solution on an open set $U \subseteq (0,
\infty)$, $y_0 \in U$, $\omega(y_0) \in (\frac{4 - 3\gamma}{3}, 2 - \gamma)$,
$G(y_0, \rho(y_0), \omega(y_0)) < 0$, and $\omega'(y_0) = 0$, then $\omega''(y_0) > 0$. -/
theorem deriv_deriv_omega_pos_of_supersonic {γ y₀ : ℝ} {U : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hU : IsOpen U) (hU_pos : U ⊆ Set.Ioi 0)
    (hsol : IsEulerPoissonSolOn γ U ρ ω) (hy₀ : y₀ ∈ U)
    (hω : ω y₀ ∈ Set.Ioo ((4 - 3 * γ) / 3) (2 - γ))
    (hG_neg : epG γ y₀ (ρ y₀) (ω y₀) < 0) (hdω0 : deriv ω y₀ = 0) :
    0 < deriv (deriv ω) y₀ := by
  have hy₀_pos : 0 < y₀ := hU_pos hy₀
  have hω_pos : 0 < ω y₀ := lt_trans (by linarith) hω.1
  rw [deriv_deriv_omega_at_critical hU hsol hy₀ hω_pos.ne' hdω0]
  have hfac1 : 4 - 3 * γ - 3 * ω y₀ < 0 := by linarith [hω.1]
  have hfac2 : 0 < 2 - γ - ω y₀ := by linarith [hω.2]
  have hfac3 : 0 < -(4 - 3 * γ) * epG γ y₀ (ρ y₀) (ω y₀) +
      y₀ ^ 2 * ω y₀ * (γ - 1) * (3 * ω y₀ + 1) :=
    add_pos (mul_pos_of_neg_of_neg (by linarith) hG_neg)
      (mul_pos (mul_pos (mul_pos (sq_pos_of_pos hy₀_pos) hω_pos) (by linarith)) (by linarith))
  exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hfac1 hfac2) hfac3)
    (mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hy₀_pos) hω_pos) hG_neg)

private lemma hasDerivAt_deriv_epG_at_deg_critical {γ y₀ : ℝ} {U : Set ℝ} {ρ ω : ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsEulerPoissonSolOn γ U ρ ω) (hy₀ : y₀ ∈ U)
    (hdω0 : deriv ω y₀ = 0) (hd2ω0 : deriv (deriv ω) y₀ = 0) :
    HasDerivAt (deriv (fun z ↦ epG γ z (ρ z) (ω z)))
      (γ * (γ - 1) * ρ y₀ ^ (γ - 1) *
        ((γ - 2) * (deriv ρ y₀ / ρ y₀) ^ 2 + deriv (deriv ρ) y₀ / ρ y₀) -
        2 * ω y₀ ^ 2) y₀ := by
  have hnhds : U ∈ 𝓝 y₀ := hU.mem_nhds hy₀
  obtain ⟨hdρ, hd2ρ, hdω, hd2ω, _⟩ := smooth_jets_of_isOpen hU hsol hy₀
  have hsol_def := hsol
  rw [isEulerPoissonSolOn_def] at hsol_def
  have hρ₀_pos : 0 < ρ y₀ := (hsol_def.2.2 y₀ hy₀).2.1
  have hdG_ev : deriv (fun z ↦ epG γ z (ρ z) (ω z)) =ᶠ[𝓝 y₀]
      fun z ↦ γ * (γ - 1) * ρ z ^ (γ - 2) * deriv ρ z -
        2 * z * ω z ^ 2 - 2 * z ^ 2 * ω z * deriv ω z := by
    filter_upwards [hnhds] with z hz
    obtain ⟨hdρ_z, _, hdω_z, _, _⟩ := smooth_jets_of_isOpen hU hsol hz
    have hrz_pos : 0 < ρ z := (hsol_def.2.2 z hz).2.1
    have hd_rpow := ((Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hrz_pos.ne')).comp z
      hdρ_z).const_mul γ
    have hω2 : HasDerivAt (fun t ↦ ω t ^ 2) (deriv ω z * ω z + ω z * deriv ω z) z :=
      (hdω_z.fun_mul hdω_z).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ sq _)
    have hd_all : HasDerivAt (fun t ↦ epG γ t (ρ t) (ω t)) _ z :=
      (hd_rpow.fun_sub ((hasDerivAt_pow 2 z).fun_mul hω2)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ epG_def γ t (ρ t) (ω t))
    rw [hd_all.deriv, show γ - 1 - 1 = γ - 2 by ring]; ring
  have hd_rpow2 : HasDerivAt (fun z ↦ ρ z ^ (γ - 2))
      ((γ - 2) * ρ y₀ ^ (γ - 2 - 1) * deriv ρ y₀) y₀ :=
    (Real.hasDerivAt_rpow_const (p := γ - 2) (Or.inl hρ₀_pos.ne')).comp y₀ hdρ
  have hd_t1 := (hd_rpow2.const_mul (γ * (γ - 1))).fun_mul hd2ρ
  have hω2_y₀ : HasDerivAt (fun z ↦ ω z ^ 2) (deriv ω y₀ * ω y₀ + ω y₀ * deriv ω y₀) y₀ :=
    (hdω.fun_mul hdω).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ sq _)
  have hd_t2 := ((hasDerivAt_id' y₀).const_mul 2).fun_mul hω2_y₀
  have hd_t3 := (((hasDerivAt_pow 2 y₀).const_mul 2).fun_mul hdω).fun_mul hd2ω
  have hd_comb := ((hd_t1.fun_sub hd_t2).fun_sub hd_t3).congr_of_eventuallyEq hdG_ev
  refine hd_comb.congr_deriv ?_
  have hr1 : ρ y₀ ^ (γ - 2) = ρ y₀ ^ (γ - 1) / ρ y₀ := by
    rw [show γ - 2 = (γ - 1) - 1 by ring, Real.rpow_sub_one hρ₀_pos.ne' (γ - 1)]
  have hr2 : ρ y₀ ^ (γ - 2 - 1) = ρ y₀ ^ (γ - 1) / ρ y₀ ^ 2 := by
    rw [Real.rpow_sub_one hρ₀_pos.ne' (γ - 2), hr1, div_div, sq]
  rw [hdω0, hd2ω0, hr1, hr2]; field_simp [hρ₀_pos.ne']; ring

private lemma hasDerivAt_deriv_epH_at_deg_critical {γ y₀ : ℝ} {U : Set ℝ} {ρ ω : ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsEulerPoissonSolOn γ U ρ ω) (hy₀ : y₀ ∈ U)
    (hdω0 : deriv ω y₀ = 0) (hd2ω0 : deriv (deriv ω) y₀ = 0) :
    HasDerivAt (deriv (fun z ↦ epH γ (ρ z) (ω z)))
      (-(4 * π / (4 - 3 * γ) * ω y₀ * deriv (deriv ρ) y₀)) y₀ := by
  have hnhds : U ∈ 𝓝 y₀ := hU.mem_nhds hy₀
  obtain ⟨hdρ, hd2ρ, hdω, hd2ω, _⟩ := smooth_jets_of_isOpen hU hsol hy₀
  have hdH_ev : deriv (fun z ↦ epH γ (ρ z) (ω z)) =ᶠ[𝓝 y₀]
      fun z ↦ (4 * ω z + (γ - 1) - 4 * π / (4 - 3 * γ) * ρ z) * deriv ω z -
        4 * π / (4 - 3 * γ) * ω z * deriv ρ z := by
    filter_upwards [hnhds] with z hz
    have hnhds_z := hU.mem_nhds hz
    obtain ⟨hdρ_z, hdω_z⟩ := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol hnhds_z
    rw [(hasDerivAt_epH hsol hnhds_z).deriv, ← hdρ_z.deriv, ← hdω_z.deriv]
  have hd_fac1 := (((hdω.const_mul 4).add_const (γ - 1)).fun_sub
    (hdρ.const_mul (4 * π / (4 - 3 * γ))))
  exact (((hd_fac1.fun_mul hd2ω).fun_sub
    ((hdω.const_mul (4 * π / (4 - 3 * γ))).fun_mul hd2ρ)).congr_of_eventuallyEq hdH_ev).congr_deriv
    (by rw [hdω0, hd2ω0]; ring)

private lemma cleared_omega_deriv3_at_deg_critical {γ y₀ : ℝ} {U : Set ℝ} {ρ ω : ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsEulerPoissonSolOn γ U ρ ω) (hy₀ : y₀ ∈ U)
    (hdω0 : deriv ω y₀ = 0) (hd2ω0 : deriv (deriv ω) y₀ = 0) :
    let Gf : ℝ → ℝ := fun z ↦ epG γ z (ρ z) (ω z)
    let Hf : ℝ → ℝ := fun z ↦ epH γ (ρ z) (ω z)
    y₀ * Gf y₀ * deriv (deriv (deriv ω)) y₀ =
      (4 - 3 * γ - 3 * ω y₀) * deriv (deriv Gf) y₀ -
        ω y₀ * (2 * Hf y₀ + 4 * y₀ * deriv Hf y₀ + y₀ ^ 2 * deriv (deriv Hf) y₀) := by
  intro Gf Hf
  have hnhds : U ∈ 𝓝 y₀ := hU.mem_nhds hy₀
  obtain ⟨_, _, hdω, hd2ω, hd3ω⟩ := smooth_jets_of_isOpen hU hsol hy₀
  have hsol_def := hsol
  rw [isEulerPoissonSolOn_def] at hsol_def
  have hdG_at := hasDerivAt_epG hsol hnhds
  have hdH_at := hasDerivAt_epH hsol hnhds
  have hd2G_at := hasDerivAt_deriv_epG_at_deg_critical hU hsol hy₀ hdω0 hd2ω0
  have hd2H_at := hasDerivAt_deriv_epH_at_deg_critical hU hsol hy₀ hdω0 hd2ω0
  have hd1_ev : (fun z ↦ (Gf z + z * deriv Gf z) * deriv ω z + z * Gf z * deriv (deriv ω) z)
      =ᶠ[𝓝 y₀] (fun z ↦ -3 * deriv ω z * Gf z + (4 - 3 * γ - 3 * ω z) * deriv Gf z -
        (2 * z * ω z * Hf z + z ^ 2 * deriv ω z * Hf z + z ^ 2 * ω z * deriv Hf z)) := by
    have h0_ev : (fun z ↦ z * Gf z * deriv ω z) =ᶠ[𝓝 y₀]
        (fun z ↦ (4 - 3 * γ - 3 * ω z) * Gf z - z ^ 2 * ω z * Hf z) := by
      filter_upwards [hnhds] with z hz
      obtain ⟨_, hdω_z⟩ := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (hU.mem_nhds hz)
      rcases hsol_def.2.2 z hz with ⟨hz_ne, _, hGz_ne, _, _⟩
      rw [hdω_z.deriv, ← epOmegaClearedRHS_eq_mul_epOmegaRHS hz_ne hGz_ne, epOmegaClearedRHS_def]
    filter_upwards [hnhds, h0_ev.deriv] with z hz hdeq
    have hnhds_z := hU.mem_nhds hz
    obtain ⟨_, _, hdω_z, hd2ω_z, _⟩ := smooth_jets_of_isOpen hU hsol hz
    have hdGz := (hasDerivAt_epG hsol hnhds_z).differentiableAt.hasDerivAt
    have hdHz := (hasDerivAt_epH hsol hnhds_z).differentiableAt.hasDerivAt
    have hl : HasDerivAt (fun t ↦ t * Gf t * deriv ω t)
        ((Gf z + z * deriv Gf z) * deriv ω z + z * Gf z * deriv (deriv ω) z) z :=
      (((hasDerivAt_id' z).fun_mul hdGz).fun_mul hd2ω_z).congr_deriv (by ring)
    have hr1 : HasDerivAt (fun t ↦ (4 - 3 * γ - 3 * ω t) * Gf t)
        (-3 * deriv ω z * Gf z + (4 - 3 * γ - 3 * ω z) * deriv Gf z) z :=
      (((hasDerivAt_const z (4 - 3 * γ)).fun_sub (hdω_z.const_mul 3)).fun_mul hdGz).congr_deriv
        (by ring)
    have hr2 : HasDerivAt (fun t ↦ t ^ 2 * ω t * Hf t)
        (2 * z * ω z * Hf z + z ^ 2 * deriv ω z * Hf z + z ^ 2 * ω z * deriv Hf z) z :=
      (((hasDerivAt_pow 2 z).fun_mul hdω_z).fun_mul hdHz).congr_deriv (by ring)
    rw [← hl.deriv, hdeq, (hr1.fun_sub hr2).deriv]
  have ht1 : HasDerivAt (fun z ↦ (Gf z + z * deriv Gf z) * deriv ω z) 0 y₀ :=
    ((hdG_at.fun_add ((hasDerivAt_id' y₀).fun_mul hd2G_at)).fun_mul hd2ω).congr_deriv
      (by rw [hdω0, hd2ω0]; ring)
  have ht2 : HasDerivAt (fun z ↦ z * Gf z * deriv (deriv ω) z)
      (y₀ * Gf y₀ * deriv (deriv (deriv ω)) y₀) y₀ :=
    (((hasDerivAt_id' y₀).fun_mul hdG_at).fun_mul hd3ω).congr_deriv (by rw [hd2ω0]; ring)
  have hlhs2 := (ht1.fun_add ht2).congr_deriv (zero_add _)
  have hrhs_a : HasDerivAt (fun z ↦ -3 * deriv ω z * Gf z) 0 y₀ :=
    ((hd2ω.const_mul (-3)).fun_mul hdG_at).congr_deriv (by rw [hdω0, hd2ω0]; ring)
  have hrhs_b : HasDerivAt (fun z ↦ (4 - 3 * γ - 3 * ω z) * deriv Gf z)
      ((4 - 3 * γ - 3 * ω y₀) * deriv (deriv Gf) y₀) y₀ :=
    (((hasDerivAt_const y₀ (4 - 3 * γ)).fun_sub (hdω.const_mul 3)).fun_mul hd2G_at).congr_deriv
      (by rw [hdω0, hd2G_at.deriv]; ring)
  have hrhs_c1 : HasDerivAt (fun z ↦ 2 * z * ω z * Hf z)
      (2 * ω y₀ * Hf y₀ + 2 * y₀ * ω y₀ * deriv Hf y₀) y₀ :=
    ((((hasDerivAt_id' y₀).const_mul 2).fun_mul hdω).fun_mul
      hdH_at.differentiableAt.hasDerivAt).congr_deriv (by rw [hdω0]; ring)
  have hrhs_c2 : HasDerivAt (fun z ↦ z ^ 2 * deriv ω z * Hf z) 0 y₀ :=
    (((hasDerivAt_pow 2 y₀).fun_mul hd2ω).fun_mul
      hdH_at.differentiableAt.hasDerivAt).congr_deriv (by rw [hdω0, hd2ω0]; ring)
  have hrhs_c3 : HasDerivAt (fun z ↦ z ^ 2 * ω z * deriv Hf z)
      (2 * y₀ * ω y₀ * deriv Hf y₀ + y₀ ^ 2 * ω y₀ * deriv (deriv Hf) y₀) y₀ :=
    (((hasDerivAt_pow 2 y₀).fun_mul hdω).fun_mul hd2H_at).congr_deriv
      (by rw [hdω0, hd2H_at.deriv]; ring)
  have hrhs2 := (hrhs_a.fun_add hrhs_b).fun_sub ((hrhs_c1.fun_add hrhs_c2).fun_add hrhs_c3)
  linarith [hlhs2.unique (hrhs2.congr_of_eventuallyEq hd1_ev)]

/-- **Strict negativity of $\omega^{(3)}(y_0)$ at degenerate critical points**: for any
$\gamma \in (1, 4/3)$ and any non-sonic solution $(\rho, \omega)$ of the self-similar Euler-Poisson
system on an open set $U \subseteq (0, \infty)$, if $y_0 \in U$,
$\omega(y_0) \in (\frac{4 - 3\gamma}{3}, 2 - \gamma)$, and $\omega'(y_0) = \omega''(y_0) = 0$, then
$\omega^{(3)}(y_0) < 0$ (both `deriv (deriv (deriv ω)) y₀` and `iteratedDeriv 3 ω y₀`). -/
theorem deriv3_omega_neg_of_critical {γ y₀ : ℝ} {U : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hU : IsOpen U) (hU_pos : U ⊆ Set.Ioi 0)
    (hsol : IsEulerPoissonSolOn γ U ρ ω) (hy₀ : y₀ ∈ U)
    (hω : ω y₀ ∈ Set.Ioo ((4 - 3 * γ) / 3) (2 - γ))
    (hdω0 : deriv ω y₀ = 0) (hd2ω0 : deriv (deriv ω) y₀ = 0) :
    deriv (deriv (deriv ω)) y₀ < 0 ∧ iteratedDeriv 3 ω y₀ < 0 := by
  suffices hmain : deriv (deriv (deriv ω)) y₀ < 0 by
    refine ⟨hmain, ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    exact hmain
  have hy₀_pos : 0 < y₀ := hU_pos hy₀
  have hy₀_ne : y₀ ≠ 0 := hy₀_pos.ne'
  have hω_pos : 0 < ω y₀ := lt_trans (by linarith) hω.1
  have hω_ne : ω y₀ ≠ 0 := hω_pos.ne'
  have h43_pos : 0 < 4 - 3 * γ := by linarith
  have h43' : 4 - γ * 3 ≠ 0 := by linarith
  have hγm1_pos : 0 < γ - 1 := by linarith
  have hnhds : U ∈ 𝓝 y₀ := hU.mem_nhds hy₀
  obtain ⟨hdρ, hd2ρ, _, _, _⟩ := smooth_jets_of_isOpen hU hsol hy₀
  have hsol_def := hsol
  rw [isEulerPoissonSolOn_def] at hsol_def
  rcases hsol_def.2.2 y₀ hy₀ with ⟨_, hρ₀_pos, hG₀_ne, _, _⟩
  have hG_solve : epG γ y₀ (ρ y₀) (ω y₀) =
      y₀ ^ 2 * ω y₀ * (γ - 1) * (3 * ω y₀ + 1) / (4 - 3 * γ) := by
    have hd2_eq := deriv_deriv_omega_at_critical hU hsol hy₀ hω_ne hdω0
    rw [hd2ω0] at hd2_eq
    have hnum0 := (div_eq_zero_iff.mp hd2_eq.symm).resolve_right
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hy₀_ne) hω_ne) hG₀_ne)
    have hlin0 := (mul_eq_zero.mp hnum0).resolve_left
      (mul_ne_zero (by linarith [hω.1]) (by linarith [hω.2]))
    rw [eq_div_iff h43_pos.ne']; linarith
  have hR_solve : γ * ρ y₀ ^ (γ - 1) = y₀ ^ 2 * ω y₀ * (ω y₀ + γ - 1) / (4 - 3 * γ) := by
    have hG_d := epG_def γ y₀ (ρ y₀) (ω y₀)
    have : γ * ρ y₀ ^ (γ - 1) = epG γ y₀ (ρ y₀) (ω y₀) + y₀ ^ 2 * ω y₀ ^ 2 := by linarith
    rw [this, hG_solve]; field_simp [h43_pos.ne', h43']; ring
  obtain ⟨hdρ_rhs, hdω_rhs⟩ := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol hnhds
  have hGom0 : epOmegaRHS γ y₀ (ρ y₀) (ω y₀) = 0 := by rw [← hdω_rhs.deriv, hdω0]
  have hH_solve : epH γ (ρ y₀) (ω y₀) =
      (γ - 1) * (3 * ω y₀ + 1) * (4 - 3 * γ - 3 * ω y₀) / (4 - 3 * γ) := by
    rw [epOmegaRHS_def, sub_eq_zero] at hGom0
    have h1 : y₀ * ω y₀ * epH γ (ρ y₀) (ω y₀) =
        (4 - 3 * γ - 3 * ω y₀) / y₀ * epG γ y₀ (ρ y₀) (ω y₀) :=
      (div_eq_iff hG₀_ne).mp hGom0.symm
    rw [hG_solve] at h1
    apply mul_left_cancel₀ (mul_ne_zero hy₀_ne hω_ne)
    rw [h1]; field_simp [hy₀_ne, h43_pos.ne']
  let Gf : ℝ → ℝ := fun z ↦ epG γ z (ρ z) (ω z)
  let Hf : ℝ → ℝ := fun z ↦ epH γ (ρ z) (ω z)
  have hdG_at : HasDerivAt Gf
      (γ * (γ - 1) * ρ y₀ ^ (γ - 1) * (y₀ * Hf y₀ / Gf y₀) - 2 * y₀ * ω y₀ ^ 2) y₀ :=
    (hasDerivAt_epG hsol hnhds).congr_deriv (by rw [← hdω_rhs.deriv, hdω0]; ring)
  have hdH_at : HasDerivAt Hf (-(4 * π / (4 - 3 * γ) * ω y₀ * deriv ρ y₀)) y₀ :=
    (hasDerivAt_epH hsol hnhds).congr_deriv (by rw [← hdω_rhs.deriv, hdω0, ← hdρ_rhs.deriv]; ring)
  have hd2ρ_eq : deriv Gf y₀ * deriv ρ y₀ + Gf y₀ * deriv (deriv ρ) y₀ =
      ρ y₀ * Hf y₀ + y₀ * deriv ρ y₀ * Hf y₀ + y₀ * ρ y₀ * deriv Hf y₀ := by
    have h_ev : (fun z ↦ Gf z * deriv ρ z) =ᶠ[𝓝 y₀] (fun z ↦ z * ρ z * Hf z) := by
      filter_upwards [hnhds] with z hz
      obtain ⟨hdρ_z, _⟩ := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (hU.mem_nhds hz)
      rcases hsol_def.2.2 z hz with ⟨_, _, hGz_ne, _, _⟩
      rw [hdρ_z.deriv, ← epRhoClearedRHS_eq_epG_mul_epRhoRHS hGz_ne, epRhoClearedRHS_def]
    have hlhs := hdG_at.fun_mul hd2ρ
    have hrhs := ((hasDerivAt_id' y₀).fun_mul hdρ).fun_mul hdH_at
    have hu := hlhs.unique (hrhs.congr_of_eventuallyEq h_ev)
    rw [← hdG_at.deriv, ← hdH_at.deriv] at hu
    linarith
  have hd2G_at := hasDerivAt_deriv_epG_at_deg_critical hU hsol hy₀ hdω0 hd2ω0
  have hd2H_at := hasDerivAt_deriv_epH_at_deg_critical hU hsol hy₀ hdω0 hd2ω0
  have hd3ω_eq : y₀ * Gf y₀ * deriv (deriv (deriv ω)) y₀ =
      (4 - 3 * γ - 3 * ω y₀) * deriv (deriv Gf) y₀ -
        ω y₀ * (2 * Hf y₀ + 4 * y₀ * deriv Hf y₀ + y₀ ^ 2 * deriv (deriv Hf) y₀) :=
    cleared_omega_deriv3_at_deg_critical hU hsol hy₀ hdω0 hd2ω0
  have hρ_ne : ρ y₀ ≠ 0 := hρ₀_pos.ne'
  have h3ω1_pos : 0 < 3 * ω y₀ + 1 := by linarith
  let q₁ : ℝ := deriv ρ y₀ / ρ y₀
  let q₂ : ℝ := deriv (deriv ρ) y₀ / ρ y₀
  let P_ρω : ℝ := 2 * ω y₀ ^ 2 + (γ - 1) * ω y₀ + (γ - 1) * (2 - γ) - Hf y₀
  have hP_eq : 4 * π / (4 - 3 * γ) * ρ y₀ * ω y₀ = P_ρω := by
    dsimp [P_ρω, Hf]; rw [epH_def]; ring
  have hq₁ : q₁ = y₀ * Hf y₀ / Gf y₀ := by
    dsimp [q₁, Hf, Gf]; rw [hdρ_rhs.deriv, epRhoRHS_def]; field_simp [hρ_ne]
  have hdH_q₁ : deriv Hf y₀ = -P_ρω * q₁ := by
    rw [hdH_at.deriv, ← hP_eq]; dsimp [q₁]; field_simp [hρ_ne]
  have hq₂ : q₂ = (Hf y₀ + y₀ * q₁ * Hf y₀ + y₀ * deriv Hf y₀ - deriv Gf y₀ * q₁) / Gf y₀ := by
    rw [eq_div_iff hG₀_ne]; dsimp [q₁, q₂]
    apply mul_left_cancel₀ hρ_ne
    have hmul : ρ y₀ * (deriv (deriv ρ) y₀ / ρ y₀ * Gf y₀) = Gf y₀ * deriv (deriv ρ) y₀ := by
      field_simp [hρ_ne]
    rw [hmul]; linear_combination (norm := (field_simp [hρ_ne]; ring)) hd2ρ_eq
  have hd2H_q₂ : deriv (deriv Hf) y₀ = -P_ρω * q₂ := by
    rw [hd2H_at.deriv, ← hP_eq]; dsimp [q₂]; field_simp [hρ_ne]
  have hdG_val : deriv Gf y₀ = (γ - 1) * (γ * ρ y₀ ^ (γ - 1)) * q₁ - 2 * y₀ * ω y₀ ^ 2 := by
    rw [hdG_at.deriv, hq₁]; ring
  have hd2G_val : deriv (deriv Gf) y₀ =
      (γ - 1) * (γ * ρ y₀ ^ (γ - 1)) * ((γ - 2) * q₁ ^ 2 + q₂) - 2 * ω y₀ ^ 2 := by
    rw [hd2G_at.deriv]; ring
  have hfinal_id : deriv (deriv (deriv ω)) y₀ * y₀ ^ 3 / (4 - 3 * γ - 3 * ω y₀) =
      -(4 - 3 * γ) / ((γ - 1) * ω y₀ ^ 2 * (3 * ω y₀ + 1)) *
        ((ω y₀ + (γ - 1)) * ((3 * γ - 1) * ω y₀ - (4 - 3 * γ) * (γ - 1)) *
          (ω y₀ - (2 - γ))) := by
    have hd3_div : deriv (deriv (deriv ω)) y₀ =
        ((4 - 3 * γ - 3 * ω y₀) * deriv (deriv Gf) y₀ -
          ω y₀ * (2 * Hf y₀ + 4 * y₀ * deriv Hf y₀ + y₀ ^ 2 * deriv (deriv Hf) y₀)) /
          (y₀ * Gf y₀) := by
      rw [eq_div_iff (mul_ne_zero hy₀_ne hG₀_ne)]; linarith [hd3ω_eq]
    have h43ω_ne : 4 - 3 * γ - 3 * ω y₀ ≠ 0 := by linarith [hω.1]
    rw [hd3_div, hd2G_val, hd2H_q₂, hq₂, hdG_val, hdH_q₁, hq₁]
    dsimp only [P_ρω, Gf, Hf] at hG₀_ne ⊢
    rw [hG_solve, hR_solve, hH_solve]
    field_simp [hy₀_ne, hω_ne, h43_pos.ne', h43', hγm1_pos.ne', h3ω1_pos.ne', h43ω_ne]
    ring
  have hl2 : 0 < (3 * γ - 1) * ω y₀ - (4 - 3 * γ) * (γ - 1) := by
    have hgt := mul_lt_mul_of_pos_left hω.1 (show 0 < 3 * γ - 1 by linarith)
    linarith [show (3 * γ - 1) * ((4 - 3 * γ) / 3) - (4 - 3 * γ) * (γ - 1) =
      2 * (4 - 3 * γ) / 3 by ring]
  have hcubic_neg :
      (ω y₀ + (γ - 1)) * ((3 * γ - 1) * ω y₀ - (4 - 3 * γ) * (γ - 1)) * (ω y₀ - (2 - γ)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by linarith) hl2) (by linarith [hω.2])
  have hpref_neg : -(4 - 3 * γ) / ((γ - 1) * ω y₀ ^ 2 * (3 * ω y₀ + 1)) < 0 :=
    div_neg_of_neg_of_pos (by linarith)
      (mul_pos (mul_pos hγm1_pos (sq_pos_of_pos hω_pos)) h3ω1_pos)
  have hrhs_pos : 0 < deriv (deriv (deriv ω)) y₀ * y₀ ^ 3 / (4 - 3 * γ - 3 * ω y₀) := by
    rw [hfinal_id]; exact mul_pos_of_neg_of_neg hpref_neg hcubic_neg
  have h43ω_neg : 4 - 3 * γ - 3 * ω y₀ < 0 := by linarith [hω.1]
  have hprod_neg : deriv (deriv (deriv ω)) y₀ * y₀ ^ 3 < 0 := by
    by_contra hge; linarith [div_nonpos_of_nonneg_of_nonpos (not_lt.mp hge) h43ω_neg.le]
  nlinarith [pow_pos hy₀_pos 3]

end CriticalPoints

/-! ### 5. Concrete Uniqueness and Far-Field Comparison Witnesses -/

section Witnesses

/-- Concrete uniqueness and real-analyticity witness on $(0, y_F(7/6))$: the Friedman solution is
real-analytic and uniquely determined among all non-sonic solutions on $(0, y_F(7/6))$ by its value
at $y_F(7/6) / 2$. -/
theorem witness_unique_friedman_subsonic :
    let U := Set.Ioo 0 (friedmanSonicPoint (7 / 6))
    AnalyticOnNhd ℝ (fun _ : ℝ ↦ friedmanRho) U ∧
    (∀ ρ ω : ℝ → ℝ, IsEulerPoissonSolOn (7 / 6) U ρ ω →
      ρ (friedmanSonicPoint (7 / 6) / 2) = friedmanRho →
      ω (friedmanSonicPoint (7 / 6) / 2) = friedmanOmega (7 / 6) →
      Set.EqOn ρ (fun _ ↦ friedmanRho) U ∧ Set.EqOn ω (fun _ ↦ friedmanOmega (7 / 6)) U) := by
  intro U
  have hsol_F := witness_friedman_subsonic_not_sonic.2.1
  have hyF : 0 < friedmanSonicPoint (7 / 6) := friedmanSonicPoint_pos (by norm_num) (by norm_num)
  have hmid : friedmanSonicPoint (7 / 6) / 2 ∈ U := ⟨by linarith, by linarith⟩
  exact ⟨(analyticOnNhd_of_isEulerPoissonSolOn_isOpen isOpen_Ioo hsol_F).1,
    fun _ _ hsol hρ hω ↦
      eqOn_of_isEulerPoissonSolOn_isPreconnected isPreconnected_Ioo hmid hsol hsol_F hρ hω⟩

/-- Concrete witness contrasting `farFieldCompF` on the two explicit self-similar solutions at
$\gamma = 7/6$: `farFieldCompF` vanishes identically along the far-field solution on $(0, \infty)$
yet takes the strictly positive value $28/5$ on the Friedman solution at $y_F(7/6)$. -/
theorem witness_farFieldCompF_farField_zero_and_friedman_pos :
    (∀ y > 0, farFieldCompF (7 / 6) y (farFieldRho (7 / 6) y) (farFieldOmega (7 / 6)) = 0) ∧
    farFieldCompF (7 / 6) (friedmanSonicPoint (7 / 6)) friedmanRho (friedmanOmega (7 / 6)) =
      28 / 5 := by
  refine ⟨fun _ hy ↦ farFieldCompF_farField (by norm_num) (by norm_num) hy, ?_⟩
  have hsonic := isSonicPoint_friedman (γ := 7 / 6) (by norm_num) (by norm_num)
  rw [isSonicPoint_iff, epG_def, sub_eq_zero] at hsonic
  have hρpos : 0 < friedmanRho := friedmanRho_pos
  have hrpow : friedmanRho ^ ((2 : ℝ) - 7 / 6) * friedmanRho ^ ((7 / 6 : ℝ) - 1) = friedmanRho := by
    rw [← Real.rpow_add hρpos, show (2 : ℝ) - 7 / 6 + (7 / 6 - 1) = 1 by ring, Real.rpow_one]
  have hωF : friedmanOmega (7 / 6) = 1 / 6 := by rw [friedmanOmega_def]; norm_num
  have hy2 : friedmanSonicPoint (7 / 6) ^ 2 =
      (7 / 6) * friedmanRho ^ ((7 / 6 : ℝ) - 1) / (1 / 6) ^ 2 := by
    rw [hωF] at hsonic; rw [eq_div_iff (by norm_num)]; linarith
  rw [farFieldCompF_def, hy2, hωF]
  have hmul : 4 * π / ((7 / 6 : ℝ) * (4 - 3 * (7 / 6))) *
      (7 / 6 * friedmanRho ^ ((7 / 6 : ℝ) - 1) / (1 / 6) ^ 2) * (1 / 6) *
      friedmanRho ^ ((2 : ℝ) - 7 / 6) =
      48 * π * (friedmanRho ^ ((2 : ℝ) - 7 / 6) * friedmanRho ^ ((7 / 6 : ℝ) - 1)) := by ring
  rw [hmul, hrpow, friedmanRho_def]
  field_simp [Real.pi_ne_zero]; norm_num

end Witnesses

end Papers.arxiv_2107_12056

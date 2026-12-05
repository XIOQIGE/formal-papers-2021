module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqing Qi, Fang Li, Shengli Tan, Xiangyun
   Zhang, "Training Generative Adversarial Networks with Adaptive Composite Gradient",
   arXiv:2111.05508 (v1), https://arxiv.org/abs/2111.05508. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05508.Defs
public import PaperLib.Optimization.Convex.ConvexInterpolation.Classes
public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Convergence of Adaptive Composite Gradient for General $n$-Player Games and Toy Games

Formalizes Section 5.2, Section 6.1 analytical toy games (`ACG.tex` lines 525–616), and compiling
counterexamples for source discrepancies under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_05508.nesterov_accelerated_gradient_rate`: Nesterov's 1983
  $\mathscr{O}(1/t^2)$ accelerated gradient convergence rate.
* `Papers.arxiv_2111_05508.nag_three_term_identity`,
  `Papers.arxiv_2111_05508.acgGeneralStep_case1_eq`,
  `Papers.arxiv_2111_05508.acgGeneralStep_case2_eq`,
  `Papers.arxiv_2111_05508.acg_three_term_identity`,
  `Papers.arxiv_2111_05508.acg_eq_nag_of_param_match`,
  `Papers.arxiv_2111_05508.acgGeneralStep_eq_nag_of_param_match`,
  `Papers.arxiv_2111_05508.exists_acg_nag_param_schedule`: Case 1/Case 2 `acgGeneralStep`
  reductions, three-term identities, parameter-matching equivalence to NAG, and existence of
  admissible time-varying parameter schedules.
* `Papers.arxiv_2111_05508.acg_potential_game_accelerated_rate`,
  `Papers.arxiv_2111_05508.acg_potential_game_case1_rate`: $\mathscr{O}(1/t^2)$ (Case 2) and
  $\mathscr{O}(1/t)$ (Case 1) convergence rates for `acgGeneralStep` trajectories on potential
  games.
* `Papers.arxiv_2111_05508.toyBilinearPayoff`, `Papers.arxiv_2111_05508.toyQuadGame2`,
  `Papers.arxiv_2111_05508.toyQuadGame3`, `Papers.arxiv_2111_05508.toyThreePlayerLoss`,
  `Papers.arxiv_2111_05508.toyThreePlayerGame`: Section 6.1 benchmark games, Nash equilibria on
  `GameTheory.zeroSumPayoff` and `MultiPlayerGame 3`, local fixed-point stationarity for
  `g_2, g_3`, and proofs that `(0, 0)` is not a global min-max saddle of `g_2` or `g_3`.
* `Papers.arxiv_2111_05508.erratum_f17_literal_false`,
  `Papers.arxiv_2111_05508.erratum_general_game_not_potential`: compiling counterexamples for the
  typographical `W_{t+1}` in `\eqref{f17}` and a jointly `1`-strongly convex `3`-smooth 2-player
  game with Nash equilibrium `(0, 0)` and non-conservative simultaneous gradient (`A(0) \neq 0`).

## Source correspondence

Read against `ACG.tex` (`arXiv:2111.05508v1`, lines 525–616):

* `Theorem \ref{T1}`, `\eqref{f15}`: `nesterov_accelerated_gradient_rate`.
* Case 1 (lines 560–566): `acgGeneralStep_case1_eq`, `acg_potential_game_case1_rate`.
* `\eqref{f16}`, `\eqref{f17}`, `Remark 4.1`: `nag_three_term_identity`,
  `acgGeneralStep_case2_eq`, `acg_three_term_identity`, `acg_eq_nag_of_param_match`,
  `acgGeneralStep_eq_nag_of_param_match`, `exists_acg_nag_param_schedule`,
  `acg_potential_game_accelerated_rate`.
* Section 6.1 (lines 590–616): `toyBilinearPayoff`, `isNashEquilibrium_toyBilinear`,
  `toyQuadGame2`, `toyQuadGame3`, `isLocalNashFixedPoint_toyQuadGame2`,
  `isLocalNashFixedPoint_toyQuadGame3`, `not_isNashEquilibrium_toyQuadGame2`,
  `not_isNashEquilibrium_toyQuadGame3`, `toyThreePlayerLoss`,
  `isNashEquilibrium_toyThreePlayerLoss`, `toyThreePlayerGame`,
  `isNashEquilibrium_toyThreePlayerGame`, `simultaneousGrad_toyThreePlayerGame_zero`.

## Formalization Notes

* Erratum 2 (`ACG.tex` line 582, `\eqref{f17}`): the left-hand side `W_{t+1}` is repeated on the
  right-hand side in place of `W_t`; `acg_three_term_identity` uses `W t`, while
  `erratum_f17_literal_false` shows the printed equation forces `g (W t) = 0`.
* Erratum 3 (`ACG.tex` lines 540–586, Section 5.2 & `Remark 4.1`): the paper applies Nesterov's
  scalar potential theorem to any game with `\ell_i \in \mathscr{F}_L^{1,1}`, uses constant
  parameters in place of Nesterov's time-varying weights `(\theta_t - 1)/\theta_{t+1}`, and
  conflates the extrapolated iterate `Y_t` with the primal iterate `x_t`.
  `erratum_general_game_not_potential` gives a 2-player game with jointly `1`-strongly convex,
  `3`-smooth `C^2` losses and Nash equilibrium `(0, 0)` whose simultaneous gradient admits no
  scalar potential (`A(0) \neq 0`); `acg_potential_game_case1_rate` and
  `acg_potential_game_accelerated_rate` prove the exact potential-game rates from `acgGeneralStep`.
* Erratum 5 (`ACG.tex` lines 596–606, Section 6.1): `g_2 = 3\theta^2 + \phi^2 + 4\theta\phi` and
  `g_3 = \theta^2 + \phi^2 - 4\theta\phi` have `(0, 0)` as a simultaneous-gradient fixed point
  (`isLocalNashFixedPoint_toyQuadGame2`, `isLocalNashFixedPoint_toyQuadGame3`), not as a global
  min-max saddle (`not_isNashEquilibrium_toyQuadGame2`, `not_isNashEquilibrium_toyQuadGame3`).
* Erratum 6 (`ACG.tex` line 613): `\ell_1(x, y, z) = -xz - yz + \frac{1}{10} z^2` is printed in
  place of `\ell_3(x, y, z)`.
-/

public section

namespace Papers.arxiv_2111_05508

noncomputable section

open PaperLib
open scoped NNReal RealInnerProductSpace

/-! ### Helper lemmas for smooth convex objectives on real Hilbert spaces -/

private lemma isProper_zero {E : Type*} [Zero E] : TauCeti.IsProper (0 : E → EReal) :=
  TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, ⟨0, EReal.zero_ne_top⟩⟩

private lemma convex_epigraph_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] :
    Convex ℝ {p : E × ℝ | (0 : E → EReal) p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp hq ⊢
  simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
  nlinarith

private lemma isSmoothConvexClass_quad_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothConvexClass L f) :
    (∀ w y : E, f w ≤ f y + ⟪gradient f y, w - y⟫ + L / 2 * ‖w - y‖ ^ 2) ∧
      (∀ y z : E, f y + ⟪gradient f y, z - y⟫ ≤ f z) := by
  rw [isSmoothConvexClass_def] at hf
  rcases hf with ⟨_, _, hquad⟩
  refine ⟨fun w y ↦ ?_, fun y z ↦ ?_⟩
  · have h2 := (hquad y w).2
    rw [norm_sub_rev y w] at h2
    linarith
  · linarith [(hquad y z).1]

/-! ### Nesterov's accelerated gradient rate -/

/-- For a convex, `beta`-smooth function `f : E → ℝ` (`beta > 0`) on a real Hilbert space `E` with
global minimizer `xStar`, Nesterov's accelerated gradient iterates
`x t = TauCeti.fistaX (gradient f) 0 ⟨beta⁻¹, inv_nonneg.2 hbeta.le⟩ TauCeti.nesterovWeight x₀ t`
satisfy `f (x t) - f xStar ≤ 2 * beta * ‖x₀ - xStar‖ ^ 2 / (t : ℝ) ^ 2` for every `t ≥ 1`. -/
theorem nesterov_accelerated_gradient_rate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {beta : ℝ} (hbeta : 0 < beta)
    {f : E → ℝ} (hf : IsSmoothConvexClass beta f)
    {xStar : E} (hxStar : ∀ z : E, f xStar ≤ f z) (x₀ : E) {t : ℕ} (ht : 1 ≤ t) :
    f (TauCeti.fistaX (gradient f) 0 ⟨beta⁻¹, inv_nonneg.2 hbeta.le⟩
        TauCeti.nesterovWeight x₀ t) - f xStar ≤
      2 * beta * ‖x₀ - xStar‖ ^ 2 / (t : ℝ) ^ 2 := by
  let gamma : ℝ≥0 := ⟨beta⁻¹, inv_nonneg.2 hbeta.le⟩
  have hgamma_pos : 0 < gamma := NNReal.coe_pos.1 (inv_pos.2 hbeta)
  have hgamma_beta : (gamma : ℝ) * beta ≤ 1 := by
    change beta⁻¹ * beta ≤ 1
    rw [inv_mul_cancel₀ hbeta.ne']
  obtain ⟨hsmooth, hconv⟩ := isSmoothConvexClass_quad_bounds hf
  have htraj := TauCeti.isAcceleratedProxGradSeq_fista (gradient f) 0 gamma
    TauCeti.isNesterovWeightSeq_nesterovWeight x₀
  have hrate := TauCeti.compositeObj_sub_le_of_isAcceleratedProxGradSeq_nesterovWeight
    isProper_zero lowerSemicontinuous_const convex_epigraph_zero hgamma_pos
    hsmooth hconv hgamma_beta htraj (z := xStar) EReal.zero_ne_top ht
  simp only [TauCeti.compositeObj_zero_right, TauCeti.fistaX_zero] at hrate
  have hsub_nonneg : 0 ≤ f (TauCeti.fistaX (gradient f) 0 gamma TauCeti.nesterovWeight x₀ t) -
      f xStar :=
    sub_nonneg.2 (hxStar _)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 ht))
  have hsq_le : (t : ℝ) ^ 2 ≤ ((t : ℝ) + 1) ^ 2 := by nlinarith
  have hrew : 2 * ‖x₀ - xStar‖ ^ 2 / ((gamma : ℝ) * ((t : ℝ) + 1) ^ 2) =
      2 * beta * ‖x₀ - xStar‖ ^ 2 / ((t : ℝ) + 1) ^ 2 := by
    change 2 * ‖x₀ - xStar‖ ^ 2 / (beta⁻¹ * ((t : ℝ) + 1) ^ 2) = _
    field_simp
  rw [hrew] at hrate
  exact hrate.trans (div_le_div_of_nonneg_left (by nlinarith [hsub_nonneg.trans hrate])
    (sq_pos_of_pos ht_pos) hsq_le)

/-! ### Three-term identities, `acgGeneralStep` bridges, and potential-game rates -/

/-- Three-term algebraic identity for Nesterov accelerated gradient iterates: any sequence `(x, y)`
satisfying `y (t + 1) = x t - alpha • g (x t)` and
`x (t + 1) = y (t + 1) + beta • (y (t + 1) - y t)` for all `t` satisfies for every `t ≥ 1` the
recurrence `x (t + 1) = x t - (alpha + alpha * beta) • g (x t) +
(alpha * beta) • g (x (t - 1)) + beta • (x t - x (t - 1))`. -/
theorem nag_three_term_identity {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (alpha beta : ℝ) (x y : ℕ → E)
    (hy : ∀ t : ℕ, y (t + 1) = x t - alpha • g (x t))
    (hx : ∀ t : ℕ, x (t + 1) = y (t + 1) + beta • (y (t + 1) - y t))
    {t : ℕ} (ht : 1 ≤ t) :
    x (t + 1) =
      x t - (alpha + alpha * beta) • g (x t) +
        (alpha * beta) • g (x (t - 1)) + beta • (x t - x (t - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel]
  rw [hx (m + 1), hy (m + 1), hy m]
  module

/-- Case 1 reduction of `acgGeneralStep`: when `¬(t % k = 0 ∧ useComposite)`, the general ACG
update coincides with standard simultaneous gradient descent `wCurr - alpha • g wCurr`. -/
theorem acgGeneralStep_case1_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E) (k : ℕ) (alpha beta₁ beta₂ : ℝ) (useComposite : Prop)
    (wPrev wCurr wBar : E) (t : ℕ) (hcase : ¬(t % k = 0 ∧ useComposite)) :
    acgGeneralStep g k alpha beta₁ beta₂ useComposite wPrev wCurr wBar t =
      wCurr - alpha • g wCurr := by
  rw [acgGeneralStep_def]
  split_ifs
  rfl

/-- Three-term composite gradient expansion: for `alpha ≠ 0`, if
`vecProj (g wPrev) (g wCurr - g wPrev) = gamma • g wPrev` and `wBar = wCurr - wPrev`, the
composite gradient update equals
`wCurr - (alpha + beta₁) • g wCurr + (beta₁ * (1 + gamma)) • g wPrev - beta₂ • (wCurr - wPrev)`.
-/
theorem acg_three_term_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E) {alpha beta₁ beta₂ gamma : ℝ} (halpha : alpha ≠ 0)
    {wPrev wCurr wBar : E}
    (hproj : vecProj (g wPrev) (g wCurr - g wPrev) = gamma • g wPrev)
    (hwBar : wBar = wCurr - wPrev) :
    wCurr - alpha • acgGeneralCompositeGrad g alpha beta₁ beta₂ wPrev wCurr wBar =
      wCurr - (alpha + beta₁) • g wCurr +
        (beta₁ * (1 + gamma)) • g wPrev - beta₂ • (wCurr - wPrev) := by
  rw [acgGeneralCompositeGrad_def]
  dsimp only
  rw [hproj, hwBar, smul_add, smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ _ halpha, mul_div_cancel₀ _ halpha]
  module

/-- Case 2 reduction of `acgGeneralStep`: when `alpha ≠ 0`, `t % k = 0`, `useComposite` holds,
`vecProj (g wPrev) (g wCurr - g wPrev) = gamma • g wPrev`, and `wBar = wCurr - wPrev`,
`acgGeneralStep` expands to the three-term recurrence with `W t` on the right-hand side. -/
theorem acgGeneralStep_case2_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E) {k t : ℕ} {alpha beta₁ beta₂ gamma : ℝ} {useComposite : Prop}
    (halpha : alpha ≠ 0) (ht : t % k = 0) (hcomp : useComposite)
    {wPrev wCurr wBar : E}
    (hproj : vecProj (g wPrev) (g wCurr - g wPrev) = gamma • g wPrev)
    (hwBar : wBar = wCurr - wPrev) :
    acgGeneralStep g k alpha beta₁ beta₂ useComposite wPrev wCurr wBar t =
      wCurr - (alpha + beta₁) • g wCurr +
        (beta₁ * (1 + gamma)) • g wPrev - beta₂ • (wCurr - wPrev) := by
  rw [acgGeneralStep_def]
  split_ifs with h
  · exact acg_three_term_identity g halpha hproj hwBar
  · exact absurd ⟨ht, hcomp⟩ h

/-- Exact equivalence between the composite gradient step and three-term NAG updates under the
parameter correspondence `alphaACG + beta₁ = alphaNAG + alphaNAG * betaNAG`,
`beta₁ * (1 + gamma) = alphaNAG * betaNAG`, and `-beta₂ = betaNAG`. -/
theorem acg_eq_nag_of_param_match {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E) {alphaACG beta₁ beta₂ alphaNAG betaNAG gamma : ℝ}
    (halpha : alphaACG ≠ 0)
    (hp1 : alphaACG + beta₁ = alphaNAG + alphaNAG * betaNAG)
    (hp2 : beta₁ * (1 + gamma) = alphaNAG * betaNAG)
    (hp3 : -beta₂ = betaNAG)
    {wPrev wCurr wBar : E}
    (hproj : vecProj (g wPrev) (g wCurr - g wPrev) = gamma • g wPrev)
    (hwBar : wBar = wCurr - wPrev) :
    wCurr - alphaACG • acgGeneralCompositeGrad g alphaACG beta₁ beta₂ wPrev wCurr wBar =
      wCurr - (alphaNAG + alphaNAG * betaNAG) • g wCurr +
        (alphaNAG * betaNAG) • g wPrev + betaNAG • (wCurr - wPrev) := by
  rw [acg_three_term_identity g halpha hproj hwBar, hp1, hp2]
  have hbeta₂ : beta₂ = -betaNAG := by linarith
  rw [hbeta₂]
  module

/-- Exact equivalence between `acgGeneralStep` in Case 2 and the three-term NAG update under the
parameter correspondence. -/
theorem acgGeneralStep_eq_nag_of_param_match {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) {k t : ℕ}
    {alphaACG beta₁ beta₂ alphaNAG betaNAG gamma : ℝ} {useComposite : Prop}
    (halpha : alphaACG ≠ 0) (ht : t % k = 0) (hcomp : useComposite)
    (hp1 : alphaACG + beta₁ = alphaNAG + alphaNAG * betaNAG)
    (hp2 : beta₁ * (1 + gamma) = alphaNAG * betaNAG)
    (hp3 : -beta₂ = betaNAG)
    {wPrev wCurr wBar : E}
    (hproj : vecProj (g wPrev) (g wCurr - g wPrev) = gamma • g wPrev)
    (hwBar : wBar = wCurr - wPrev) :
    acgGeneralStep g k alphaACG beta₁ beta₂ useComposite wPrev wCurr wBar t =
      wCurr - (alphaNAG + alphaNAG * betaNAG) • g wCurr +
        (alphaNAG * betaNAG) • g wPrev + betaNAG • (wCurr - wPrev) := by
  rw [acgGeneralStep_def]
  split_ifs with h
  · exact acg_eq_nag_of_param_match g halpha hp1 hp2 hp3 hproj hwBar
  · exact absurd ⟨ht, hcomp⟩ h

/-- Existence of a strictly positive step-size and momentum parameter schedule matching the
time-varying Nesterov acceleration weights `(nesterovWeight t - 1) / nesterovWeight (t + 1)` for
any `L > 0` and projection scalar sequence satisfying `-1 / 2 < gamma t`. -/
theorem exists_acg_nag_param_schedule {L : ℝ} (hL : 0 < L) (gamma : ℕ → ℝ)
    (hgamma : ∀ t ≥ 1, -(1 / 2 : ℝ) < gamma t) :
    ∃ alpha beta₁ beta₂ : ℕ → ℝ,
      alpha 0 = L⁻¹ ∧
      (∀ t ≥ 1, 0 < alpha t ∧
        alpha t + beta₁ t =
          L⁻¹ + L⁻¹ * ((TauCeti.nesterovWeight t - 1) / TauCeti.nesterovWeight (t + 1)) ∧
        beta₁ t * (1 + gamma t) =
          L⁻¹ * ((TauCeti.nesterovWeight t - 1) / TauCeti.nesterovWeight (t + 1)) ∧
        -beta₂ t = (TauCeti.nesterovWeight t - 1) / TauCeti.nesterovWeight (t + 1)) := by
  let b : ℕ → ℝ := fun t ↦ (TauCeti.nesterovWeight t - 1) / TauCeti.nesterovWeight (t + 1)
  let beta₁ : ℕ → ℝ := fun t ↦ L⁻¹ * b t / (1 + gamma t)
  let alpha : ℕ → ℝ := fun t ↦ L⁻¹ * (1 + b t) - beta₁ t
  let beta₂ : ℕ → ℝ := fun t ↦ -b t
  refine ⟨alpha, beta₁, beta₂, ?_, fun t ht ↦ ?_⟩
  · simp [alpha, beta₁, b]
  · have hb_nonneg : 0 ≤ b t := by
      dsimp [b]
      exact div_nonneg (sub_nonneg.2 (TauCeti.one_le_nesterovWeight t))
        (TauCeti.nesterovWeight_pos (t + 1)).le
    have hb_lt_one : b t < 1 := by
      dsimp [b]
      exact (div_lt_one (TauCeti.nesterovWeight_pos (t + 1))).2
        (lt_trans (sub_lt_self _ zero_lt_one)
          (TauCeti.nesterovWeight_strictMono (Nat.lt_succ_self t)))
    have hg_pos : 0 < 1 + gamma t := by linarith [hgamma t ht]
    have hnum_pos : 0 < 1 + (1 + b t) * gamma t := by
      by_cases hgn : 0 ≤ gamma t
      · nlinarith
      · have hgt : -(1 / 2 : ℝ) < gamma t := hgamma t ht
        have h1b_lt : 1 + b t < 2 := by linarith
        nlinarith
    have halpha_eq : alpha t = L⁻¹ * (1 + (1 + b t) * gamma t) / (1 + gamma t) := by
      dsimp only [alpha, beta₁]
      field_simp [hg_pos.ne']
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [halpha_eq]
      exact div_pos (mul_pos (inv_pos.2 hL) hnum_pos) hg_pos
    · dsimp only [alpha]
      ring
    · dsimp only [beta₁]
      exact div_mul_cancel₀ _ hg_pos.ne'
    · dsimp only [beta₂]
      ring

/-- Potential-game $\mathscr{O}(1/t^2)$ convergence rate for `acgGeneralStep`: when
`g = gradient Phi` for a convex, `L`-smooth potential `Phi : E → ℝ` (`0 < L`) with global
minimizer `wStar` and an `acgGeneralStep` sequence `Y` (`k = 1`, `wBar t = Y t - Y (t - 1)`)
follows the time-varying Nesterov parameter schedule, `Y t` agrees identically with `TauCeti.fistaY`
and the associated primal iterate `Y (t - 1) - L⁻¹ • g (Y (t - 1))` achieves
`Phi (Y (t - 1) - L⁻¹ • g (Y (t - 1))) - Phi wStar ≤ 2 * L * ‖W₀ - wStar‖ ^ 2 / (t : ℝ) ^ 2`
for every `t ≥ 1`. -/
theorem acg_potential_game_accelerated_rate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} (hL : 0 < L)
    {Phi : E → ℝ} (hPhi : IsSmoothConvexClass L Phi)
    {g : E → E} (hg : g = gradient Phi)
    (alpha beta₁ beta₂ gamma : ℕ → ℝ) (useComposite : ℕ → Prop)
    (Y : ℕ → E) {W₀ : E} (hY0 : Y 0 = W₀)
    (hY_step : ∀ t : ℕ, Y (t + 1) =
      acgGeneralStep g 1 (alpha t) (beta₁ t) (beta₂ t) (useComposite t)
        (Y (t - 1)) (Y t) (Y t - Y (t - 1)) t)
    (halpha0 : alpha 0 = L⁻¹)
    (halpha_ne : ∀ t ≥ 1, alpha t ≠ 0)
    (hcomp : ∀ t ≥ 1, useComposite t)
    (hproj : ∀ t ≥ 1, vecProj (g (Y (t - 1))) (g (Y t) - g (Y (t - 1))) =
      gamma t • g (Y (t - 1)))
    (hp1 : ∀ t ≥ 1, alpha t + beta₁ t =
      L⁻¹ + L⁻¹ * ((TauCeti.nesterovWeight t - 1) / TauCeti.nesterovWeight (t + 1)))
    (hp2 : ∀ t ≥ 1, beta₁ t * (1 + gamma t) =
      L⁻¹ * ((TauCeti.nesterovWeight t - 1) / TauCeti.nesterovWeight (t + 1)))
    (hp3 : ∀ t ≥ 1, -beta₂ t =
      (TauCeti.nesterovWeight t - 1) / TauCeti.nesterovWeight (t + 1))
    {wStar : E} (hwStar : ∀ z : E, Phi wStar ≤ Phi z) {t : ℕ} (ht : 1 ≤ t) :
    Y t = TauCeti.fistaY g 0 ⟨L⁻¹, inv_nonneg.2 hL.le⟩ TauCeti.nesterovWeight W₀ t ∧
      Phi (Y (t - 1) - L⁻¹ • g (Y (t - 1))) - Phi wStar ≤
        2 * L * ‖W₀ - wStar‖ ^ 2 / (t : ℝ) ^ 2 := by
  let gam : ℝ≥0 := ⟨L⁻¹, inv_nonneg.2 hL.le⟩
  let xF : ℕ → E := TauCeti.fistaX g 0 gam TauCeti.nesterovWeight W₀
  let yF : ℕ → E := TauCeti.fistaY g 0 gam TauCeti.nesterovWeight W₀
  have hy_eq : ∀ n : ℕ, Y n = yF n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | m
      · rw [hY0]
        rfl
      · have hstep0 := hY_step 0
        rw [acgGeneralStep_def] at hstep0
        have hY1_eq : Y 1 = W₀ - L⁻¹ • g W₀ := by
          split_ifs at hstep0
          · rw [acgGeneralCompositeGrad_def] at hstep0
            dsimp only at hstep0
            simp only [Nat.zero_sub, hY0, sub_self, vecProj_def, inner_zero_right, zero_div,
              zero_smul, smul_zero, add_zero] at hstep0
            rw [halpha0] at hstep0
            exact hstep0
          · simp only [Nat.zero_add, hY0, halpha0] at hstep0
            exact hstep0
        have hyF1 : yF 1 = W₀ - L⁻¹ • g W₀ := by
          dsimp only [yF]
          rw [TauCeti.fistaY_succ, TauCeti.nesterovWeight_zero, sub_self, zero_div, zero_smul,
            add_zero, TauCeti.fistaX_succ, TauCeti.fistaY_zero,
            TauCeti.proxGradStep_zero_regularizer]
          rfl
        exact hY1_eq.trans hyF1.symm
      · have hm1 : Y (m + 1) = yF (m + 1) := ih (m + 1) (by omega)
        have hm0 : Y m = yF m := ih m (by omega)
        let b : ℝ :=
          (TauCeti.nesterovWeight (m + 1) - 1) / TauCeti.nesterovWeight (m + 1 + 1)
        have hstep := hY_step (m + 1)
        simp only [Nat.add_sub_cancel] at hstep
        have hmatch := acgGeneralStep_eq_nag_of_param_match g (halpha_ne (m + 1) (by omega))
          (Nat.mod_one (m + 1)) (hcomp (m + 1) (by omega)) (hp1 (m + 1) (by omega))
          (hp2 (m + 1) (by omega)) (hp3 (m + 1) (by omega)) (hproj (m + 1) (by omega)) rfl
        simp only [Nat.add_sub_cancel] at hmatch
        rw [← hstep, hm1, hm0] at hmatch
        have hx1 : xF (m + 1) = yF m - L⁻¹ • g (yF m) := by
          dsimp only [xF, yF]
          rw [TauCeti.fistaX_succ, TauCeti.proxGradStep_zero_regularizer]
          rfl
        have hx2 : xF (m + 2) = yF (m + 1) - L⁻¹ • g (yF (m + 1)) := by
          dsimp only [xF, yF]
          rw [TauCeti.fistaX_succ, TauCeti.proxGradStep_zero_regularizer]
          rfl
        have hy2 : yF (m + 2) = xF (m + 2) + b • (xF (m + 2) - xF (m + 1)) := by
          dsimp only [yF, xF, b]
          exact TauCeti.fistaY_succ g 0 gam TauCeti.nesterovWeight W₀ (m + 1)
        rw [hy2, hx2, hx1]
        rw [show m + 1 + 1 = m + 2 by omega] at hmatch
        rw [hmatch]
        dsimp only [b]
        module
  refine ⟨hy_eq t, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel]
  have hx_eq : Y m - L⁻¹ • g (Y m) =
      TauCeti.fistaX (gradient Phi) 0 gam TauCeti.nesterovWeight W₀ (m + 1) := by
    rw [hy_eq m, ← hg]
    dsimp only [yF]
    rw [TauCeti.fistaX_succ, TauCeti.proxGradStep_zero_regularizer]
    rfl
  rw [hx_eq]
  exact nesterov_accelerated_gradient_rate hL hPhi hwStar W₀ ht

/-- Case 1 potential-game convergence rate for `acgGeneralStep`: when `g = gradient Phi` for a
convex, `L`-smooth potential `Phi : E → ℝ` (`0 < L`), `0 < alpha ≤ 1 / L`, and the trajectory
generated by `acgGeneralStep` remains in Case 1 (`¬(n % k = 0 ∧ useComposite n)`),
`Phi (W t) - Phi wStar ≤ ‖W₀ - wStar‖ ^ 2 / (2 * alpha * (t : ℝ))` for every `t ≥ 1`. -/
theorem acg_potential_game_case1_rate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L alpha : ℝ} (hL : 0 < L)
    (halpha_pos : 0 < alpha) (halpha_le : alpha ≤ 1 / L)
    {Phi : E → ℝ} (hPhi : IsSmoothConvexClass L Phi)
    {g : E → E} (hg : g = gradient Phi)
    (k : ℕ) (beta₁ beta₂ : ℝ) (useComposite : ℕ → Prop)
    {W wBar : ℕ → E} {W₀ : E} (hW0 : W 0 = W₀)
    (hW_step : ∀ n : ℕ, W (n + 1) =
      acgGeneralStep g k alpha beta₁ beta₂ (useComposite n) (W (n - 1)) (W n) (wBar n) n)
    (hcase : ∀ n : ℕ, ¬(n % k = 0 ∧ useComposite n))
    {wStar : E} (hwStar : ∀ z : E, Phi wStar ≤ Phi z) {t : ℕ} (ht : 1 ≤ t) :
    Phi (W t) - Phi wStar ≤ ‖W₀ - wStar‖ ^ 2 / (2 * alpha * (t : ℝ)) := by
  let gamma : ℝ≥0 := ⟨alpha, halpha_pos.le⟩
  have hgamma_pos : 0 < gamma := NNReal.coe_pos.1 halpha_pos
  have hgamma_L : (gamma : ℝ) * L ≤ 1 := (le_div_iff₀ hL).1 halpha_le
  have hW_eq : ∀ n : ℕ, W n = TauCeti.proxGradIter (gradient Phi) 0 gamma W₀ n := by
    intro n
    induction n with
    | zero => rw [hW0, TauCeti.proxGradIter_zero]
    | succ n ih =>
      rw [hW_step n, acgGeneralStep_case1_eq g k alpha beta₁ beta₂ (useComposite n)
        (W (n - 1)) (W n) (wBar n) n (hcase n), hg, ih, TauCeti.proxGradIter_zero_regularizer_succ]
      rfl
  obtain ⟨hsmooth, hconv⟩ := isSmoothConvexClass_quad_bounds hPhi
  have hsub_nonneg : 0 ≤ Phi (W t) - Phi wStar := sub_nonneg.2 (hwStar _)
  have hrate := TauCeti.compositeObj_proxGradIter_sub_le isProper_zero lowerSemicontinuous_const
    convex_epigraph_zero hgamma_pos (fun u v ↦ hsmooth v u) hconv hgamma_L W₀ (z := wStar)
    EReal.zero_ne_top ht
  simp only [TauCeti.compositeObj_zero_right] at hrate
  rw [← hW_eq t] at hrate
  change Phi (W t) - Phi wStar ≤ ‖W₀ - wStar‖ ^ 2 / (2 * alpha * (t : ℝ)) at hrate
  linarith [hsub_nonneg]

/-! ### Analytical toy games -/

/-- First 1D toy bilinear game payoff `g₁(\theta, \phi) = \theta \phi`. -/
def toyBilinearPayoff (theta phi : ℝ) : ℝ := theta * phi

/-- Defining formula for `toyBilinearPayoff`. -/
theorem toyBilinearPayoff_def (theta phi : ℝ) :
    toyBilinearPayoff theta phi = theta * phi := by
  unfold toyBilinearPayoff; rfl

/-- `(0, 0)` is a Nash equilibrium of the 1D zero-sum bilinear game
`\min_\theta \max_\phi \theta \phi` on the canonical `GameTheory.zeroSumPayoff` carrier. -/
theorem isNashEquilibrium_toyBilinear :
    GameTheory.IsNashEquilibrium (GameTheory.zeroSumPayoff toyBilinearPayoff)
      (GameTheory.twoPlayerProfile 0 0) := by
  rw [GameTheory.isNashEquilibrium_zeroSumPayoff_iff]
  intro x _ y _
  simp [toyBilinearPayoff_def]

/-- Second 1D toy quadratic game payoff `g₂(\theta, \phi) = 3\theta^2 + \phi^2 + 4\theta\phi`. -/
def toyQuadGame2 (theta phi : ℝ) : ℝ :=
  3 * theta ^ 2 + phi ^ 2 + 4 * theta * phi

/-- Defining formula for `toyQuadGame2`. -/
theorem toyQuadGame2_def (theta phi : ℝ) :
    toyQuadGame2 theta phi = 3 * theta ^ 2 + phi ^ 2 + 4 * theta * phi := by
  unfold toyQuadGame2; rfl

/-- Third 1D toy quadratic game payoff `g₃(\theta, \phi) = \theta^2 + \phi^2 - 4\theta\phi`. -/
def toyQuadGame3 (theta phi : ℝ) : ℝ :=
  theta ^ 2 + phi ^ 2 - 4 * theta * phi

/-- Defining formula for `toyQuadGame3`. -/
theorem toyQuadGame3_def (theta phi : ℝ) :
    toyQuadGame3 theta phi = theta ^ 2 + phi ^ 2 - 4 * theta * phi := by
  unfold toyQuadGame3; rfl

/-- `(0, 0)` is a stationary fixed point of the min-max simultaneous gradient
`(\partial_\theta g_2, -\partial_\phi g_2)` for `toyQuadGame2`. -/
theorem isLocalNashFixedPoint_toyQuadGame2 :
    IsLocalNashFixedPoint
      (fun p : ℝ × ℝ ↦
        (deriv (fun t ↦ toyQuadGame2 t p.2) p.1, -deriv (fun s ↦ toyQuadGame2 p.1 s) p.2))
      (0, 0) := by
  rw [isLocalNashFixedPoint_iff]
  have hd1 : deriv (fun t : ℝ ↦ toyQuadGame2 t 0) 0 = 0 := by
    have hfun : (fun t : ℝ ↦ toyQuadGame2 t 0) = fun t : ℝ ↦ 3 * (t * t) := by
      ext t; simp [toyQuadGame2_def]; ring
    rw [hfun]
    have h0 : HasDerivAt (fun t : ℝ ↦ 3 * (t * t)) (3 * (1 * 0 + 0 * 1)) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ))).const_mul 3
    simp [h0.deriv]
  have hd2 : deriv (fun s : ℝ ↦ toyQuadGame2 0 s) 0 = 0 := by
    have hfun : (fun s : ℝ ↦ toyQuadGame2 0 s) = fun s : ℝ ↦ s * s := by
      ext s; simp [toyQuadGame2_def]; ring
    rw [hfun]
    have h0 : HasDerivAt (fun s : ℝ ↦ s * s) (1 * 0 + 0 * 1) 0 :=
      (hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ))
    simp [h0.deriv]
  ext <;> simp [hd1, hd2]

/-- `(0, 0)` is a stationary fixed point of the min-max simultaneous gradient
`(\partial_\theta g_3, -\partial_\phi g_3)` for `toyQuadGame3`. -/
theorem isLocalNashFixedPoint_toyQuadGame3 :
    IsLocalNashFixedPoint
      (fun p : ℝ × ℝ ↦
        (deriv (fun t ↦ toyQuadGame3 t p.2) p.1, -deriv (fun s ↦ toyQuadGame3 p.1 s) p.2))
      (0, 0) := by
  rw [isLocalNashFixedPoint_iff]
  have hd1 : deriv (fun t : ℝ ↦ toyQuadGame3 t 0) 0 = 0 := by
    have hfun : (fun t : ℝ ↦ toyQuadGame3 t 0) = fun t : ℝ ↦ t * t := by
      ext t; simp [toyQuadGame3_def]; ring
    rw [hfun]
    have h0 : HasDerivAt (fun t : ℝ ↦ t * t) (1 * 0 + 0 * 1) 0 :=
      (hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ))
    simp [h0.deriv]
  have hd2 : deriv (fun s : ℝ ↦ toyQuadGame3 0 s) 0 = 0 := by
    have hfun : (fun s : ℝ ↦ toyQuadGame3 0 s) = fun s : ℝ ↦ s * s := by
      ext s; simp [toyQuadGame3_def]; ring
    rw [hfun]
    have h0 : HasDerivAt (fun s : ℝ ↦ s * s) (1 * 0 + 0 * 1) 0 :=
      (hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ))
    simp [h0.deriv]
  ext <;> simp [hd1, hd2]

/-- `(0, 0)` is NOT a global zero-sum Nash equilibrium of `toyQuadGame2` because `g_2(0, \phi) =
\phi^2` is convex rather than concave in `\phi`. -/
theorem not_isNashEquilibrium_toyQuadGame2 :
    ¬ GameTheory.IsNashEquilibrium (GameTheory.zeroSumPayoff toyQuadGame2)
        (GameTheory.twoPlayerProfile 0 0) := by
  rw [GameTheory.isNashEquilibrium_zeroSumPayoff_iff]
  intro h
  have hy := h 0 trivial 1 trivial
  simp only [toyQuadGame2_def] at hy
  norm_num at hy

/-- `(0, 0)` is NOT a global zero-sum Nash equilibrium of `toyQuadGame3` because `g_3(0, \phi) =
\phi^2` is convex rather than concave in `\phi`. -/
theorem not_isNashEquilibrium_toyQuadGame3 :
    ¬ GameTheory.IsNashEquilibrium (GameTheory.zeroSumPayoff toyQuadGame3)
        (GameTheory.twoPlayerProfile 0 0) := by
  rw [GameTheory.isNashEquilibrium_zeroSumPayoff_iff]
  intro h
  have hy := h 0 trivial 1 trivial
  simp only [toyQuadGame3_def] at hy
  norm_num at hy

/-- Loss profile for the three-player game:
`\ell_0(x,y,z) = (1/4)x^2 + xy + xz`, `\ell_1(x,y,z) = -xy + (1/10)y^2 + yz`,
`\ell_2(x,y,z) = -xz - yz + (1/10)z^2`. -/
def toyThreePlayerLoss (i : Fin 3) (w : Fin 3 → ℝ) : ℝ :=
  match i with
  | 0 => (1 / 4 : ℝ) * (w 0) ^ 2 + w 0 * w 1 + w 0 * w 2
  | 1 => -(w 0 * w 1) + (1 / 10 : ℝ) * (w 1) ^ 2 + w 1 * w 2
  | 2 => -(w 0 * w 2) - w 1 * w 2 + (1 / 10 : ℝ) * (w 2) ^ 2

/-- Defining formula for `toyThreePlayerLoss`. -/
theorem toyThreePlayerLoss_def (i : Fin 3) (w : Fin 3 → ℝ) :
    toyThreePlayerLoss i w =
      match i with
      | 0 => (1 / 4 : ℝ) * (w 0) ^ 2 + w 0 * w 1 + w 0 * w 2
      | 1 => -(w 0 * w 1) + (1 / 10 : ℝ) * (w 1) ^ 2 + w 1 * w 2
      | 2 => -(w 0 * w 2) - w 1 * w 2 + (1 / 10 : ℝ) * (w 2) ^ 2 := by
  unfold toyThreePlayerLoss; rfl

/-- Player-`0` loss evaluation for `toyThreePlayerLoss`. -/
@[simp] theorem toyThreePlayerLoss_zero (w : Fin 3 → ℝ) :
    toyThreePlayerLoss 0 w = (1 / 4 : ℝ) * (w 0) ^ 2 + w 0 * w 1 + w 0 * w 2 := by
  simp [toyThreePlayerLoss_def]

/-- Player-`1` loss evaluation for `toyThreePlayerLoss`. -/
@[simp] theorem toyThreePlayerLoss_one (w : Fin 3 → ℝ) :
    toyThreePlayerLoss 1 w = -(w 0 * w 1) + (1 / 10 : ℝ) * (w 1) ^ 2 + w 1 * w 2 := by
  simp [toyThreePlayerLoss_def]

/-- Player-`2` loss evaluation for `toyThreePlayerLoss`. -/
@[simp] theorem toyThreePlayerLoss_two (w : Fin 3 → ℝ) :
    toyThreePlayerLoss 2 w = -(w 0 * w 2) - w 1 * w 2 + (1 / 10 : ℝ) * (w 2) ^ 2 := by
  simp [toyThreePlayerLoss_def]

/-- `(0, 0, 0)` is a Nash equilibrium of the three-player game `toyThreePlayerLoss`. -/
theorem isNashEquilibrium_toyThreePlayerLoss :
    GameTheory.IsNashEquilibrium (fun i w ↦ -toyThreePlayerLoss i w) 0 := by
  rw [GameTheory.isNashEquilibrium_iff]
  intro i y
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, toyThreePlayerLoss_zero, one_div, Function.update_self,
      ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne, Pi.zero_apply, mul_zero,
      add_zero, Fin.reduceEq, OfNat.ofNat_ne_zero, zero_pow, neg_zero, Left.neg_nonpos_iff]
    positivity
  · simp only [Fin.mk_one, Fin.isValue, toyThreePlayerLoss_one, ne_eq, zero_ne_one,
      not_false_eq_true, Function.update_of_ne, Pi.zero_apply, Function.update_self, zero_mul,
      neg_zero, one_div, zero_add, Fin.reduceEq, mul_zero, add_zero, OfNat.ofNat_ne_zero,
      zero_pow, Left.neg_nonpos_iff]
    positivity
  · simp only [Fin.reduceFinMk, Fin.isValue, toyThreePlayerLoss_two, ne_eq, Fin.reduceEq,
      not_false_eq_true, Function.update_of_ne, Pi.zero_apply, Function.update_self, zero_mul,
      neg_zero, sub_self, one_div, zero_add, mul_zero, OfNat.ofNat_ne_zero, zero_pow, add_zero,
      Left.neg_nonpos_iff]
    positivity

private lemma contDiff_proj_fin3 (k : Fin 3) :
    ContDiff ℝ 2 (fun w : Fin 3 → EuclideanSpace ℝ (Fin 1) ↦ (w k).ofLp 0) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 1))
        k))).contDiff

/-- Instantiation of `MultiPlayerGame 3` for `toyThreePlayerLoss`. -/
@[expose] def toyThreePlayerGame : MultiPlayerGame 3 where
  dim := fun _ ↦ 1
  loss i w := toyThreePlayerLoss i (fun k ↦ (w k).ofLp 0)
  contDiff_loss i := by
    have h0 := contDiff_proj_fin3 0
    have h1 := contDiff_proj_fin3 1
    have h2 := contDiff_proj_fin3 2
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · have hl : (fun w : Fin 3 → EuclideanSpace ℝ (Fin 1) ↦
          toyThreePlayerLoss 0 (fun k ↦ (w k).ofLp 0)) =
          fun w ↦ (1 / 4 : ℝ) * ((w 0).ofLp 0) ^ 2 + (w 0).ofLp 0 * (w 1).ofLp 0 +
            (w 0).ofLp 0 * (w 2).ofLp 0 := by ext w; simp [toyThreePlayerLoss_zero]
      rw [hl]
      exact ((contDiff_const.mul (h0.pow 2)).add (h0.mul h1)).add (h0.mul h2)
    · have hl : (fun w : Fin 3 → EuclideanSpace ℝ (Fin 1) ↦
          toyThreePlayerLoss 1 (fun k ↦ (w k).ofLp 0)) =
          fun w ↦ -((w 0).ofLp 0 * (w 1).ofLp 0) + (1 / 10 : ℝ) * ((w 1).ofLp 0) ^ 2 +
            (w 1).ofLp 0 * (w 2).ofLp 0 := by ext w; simp [toyThreePlayerLoss_one]
      rw [hl]
      exact (((h0.mul h1).neg).add (contDiff_const.mul (h1.pow 2))).add (h1.mul h2)
    · have hl : (fun w : Fin 3 → EuclideanSpace ℝ (Fin 1) ↦
          toyThreePlayerLoss 2 (fun k ↦ (w k).ofLp 0)) =
          fun w ↦ -((w 0).ofLp 0 * (w 2).ofLp 0) - (w 1).ofLp 0 * (w 2).ofLp 0 +
            (1 / 10 : ℝ) * ((w 2).ofLp 0) ^ 2 := by ext w; simp [toyThreePlayerLoss_two]
      rw [hl]
      exact (((h0.mul h2).neg).sub (h1.mul h2)).add (contDiff_const.mul (h2.pow 2))

/-- `(0, 0, 0)` is a Nash equilibrium of the `MultiPlayerGame 3` instance `toyThreePlayerGame`. -/
theorem isNashEquilibrium_toyThreePlayerGame :
    GameTheory.IsNashEquilibrium (fun i w ↦ -toyThreePlayerGame.loss i w) 0 := by
  rw [GameTheory.isNashEquilibrium_iff]
  dsimp only [toyThreePlayerGame]
  intro i u
  have h0 := (GameTheory.isNashEquilibrium_iff.1 isNashEquilibrium_toyThreePlayerLoss) i
    (u.ofLp 0)
  convert h0 using 3
  · ext k
    by_cases hk : k = i
    · subst hk; erw [Function.update_self]; simp
    · erw [Function.update_of_ne hk]; simp [hk]; rfl
  · ext k; rfl

/-- At `(0, 0, 0)`, the simultaneous gradient of `toyThreePlayerGame` vanishes. -/
theorem simultaneousGrad_toyThreePlayerGame_zero :
    simultaneousGrad toyThreePlayerGame 0 = 0 :=
  simultaneousGrad_eq_zero_of_isNashEquilibrium toyThreePlayerGame
    isNashEquilibrium_toyThreePlayerGame

/-! ### Compiling counterexamples for general-game errata -/

/-- If a literal three-term equation repeats `W (t + 1)` on both sides at `alpha = 1`, `beta₁ = 0`,
and `beta₂ = 0`, then `g (W t) = 0` is forced at every iterate. -/
theorem erratum_f17_literal_false {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (W : ℕ → E) (gamma : ℝ) (wBar : E) (t : ℕ)
    (hlit : W (t + 1) =
      W (t + 1) - ((1 : ℝ) + 0) • g (W t) +
        ((0 : ℝ) * (1 + gamma)) • g (W (t - 1)) - (0 : ℝ) • wBar) :
    g (W t) = 0 := by
  simp only [add_zero, one_smul, zero_mul, zero_smul, sub_zero] at hlit
  have hsub : W (t + 1) - g (W t) = W (t + 1) - 0 := by
    rw [sub_zero]
    exact hlit.symm
  exact sub_right_inj.1 hsub

private def coordCLM2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap)

private lemma coordCLM2_apply (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    coordCLM2 i w = w.ofLp i := rfl

private lemma hasFDerivAt_coordCLM2 (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun u ↦ u.ofLp i) (coordCLM2 i) w :=
  (coordCLM2 i).hasFDerivAt

private lemma hasFDerivAt_quadratic2 (a b c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin 2) ↦
        a * (u.ofLp 0) ^ 2 + b * (u.ofLp 0 * u.ofLp 1) + c * (u.ofLp 1) ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then 2 * a * w.ofLp 0 + b * w.ofLp 1
        else b * w.ofLp 0 + 2 * c * w.ofLp 1))
      w := by
  have h0 := hasFDerivAt_coordCLM2 0 w
  have h1 := hasFDerivAt_coordCLM2 1 w
  have hf := ((h0.pow 2).const_mul a).add ((h0.mul h1).const_mul b) |>.add
    ((h1.pow 2).const_mul c)
  convert hf using 1
  ext h
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, coordCLM2_apply]
  ring

private lemma quadratic2_bregman_bounds {a b c L μ : ℝ}
    (hlo : ∀ x y : ℝ, μ / 2 * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + b * (x * y) + c * y ^ 2)
    (hhi : ∀ x y : ℝ, a * x ^ 2 + b * (x * y) + c * y ^ 2 ≤ L / 2 * (x ^ 2 + y ^ 2))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦
      a * (w.ofLp 0) ^ 2 + b * (w.ofLp 0 * w.ofLp 1) + c * (w.ofLp 1) ^ 2
    let grad_v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then 2 * a * v.ofLp 0 + b * v.ofLp 1 else b * v.ofLp 0 + 2 * c * v.ofLp 1
    μ / 2 * ‖u - v‖ ^ 2 ≤ f u - f v - ⟪grad_v, u - v⟫ ∧
      f u - f v - ⟪grad_v, u - v⟫ ≤ L / 2 * ‖u - v‖ ^ 2 := by
  intro f grad_v
  have hnorm_sq : ‖u - v‖ ^ 2 = (u.ofLp 0 - v.ofLp 0) ^ 2 + (u.ofLp 1 - v.ofLp 1) ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply,
      Real.norm_eq_abs, sq_abs]
  have hid : f u - f v - ⟪grad_v, u - v⟫ =
      a * (u.ofLp 0 - v.ofLp 0) ^ 2 + b * ((u.ofLp 0 - v.ofLp 0) * (u.ofLp 1 - v.ofLp 1)) +
        c * (u.ofLp 1 - v.ofLp 1) ^ 2 := by
    simp only [f, grad_v, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, ↓reduceIte, one_ne_zero, WithLp.ofLp_sub, Pi.sub_apply]
    ring
  rw [hid, hnorm_sq]
  exact ⟨hlo _ _, hhi _ _⟩

/-- Jointly `1`-strongly convex, `3`-smooth, `C^2` counterexample showing that individual losses
satisfying `\ell_i \in \mathscr{F}_{\mu, L}^{1,1}` with a Nash equilibrium at `(0, 0)` still need
not define a potential game:
for `\ell_1(x, y) = x^2 + x y + y^2` and `\ell_2(x, y) = x^2 - x y + y^2` on
`EuclideanSpace ℝ (Fin 2)`, both losses are `ContDiff ℝ 2`, belong to `IsSmoothConvexClass 3` and
`Optimization.IsSmoothStronglyConvex 1 (3 : WithTop ℝ)`, `(0, 0)` is a global Nash equilibrium,
yet their simultaneous gradient `g(x, y) = (2x + y, 2y - x)` admits no differentiable scalar
potential (`gradient Φ = g`) and its Hessian skew-symmetric part is nonzero
(`gameHessianSkew g 0 0 1 = 1`). -/
theorem erratum_general_game_not_potential :
    let ℓ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦
      (w.ofLp 0) ^ 2 + w.ofLp 0 * w.ofLp 1 + (w.ofLp 1) ^ 2
    let ℓ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦
      (w.ofLp 0) ^ 2 - w.ofLp 0 * w.ofLp 1 + (w.ofLp 1) ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w ↦
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then 2 * w.ofLp 0 + w.ofLp 1 else 2 * w.ofLp 1 - w.ofLp 0
    ContDiff ℝ 2 ℓ₁ ∧ ContDiff ℝ 2 ℓ₂ ∧
      IsSmoothConvexClass 3 ℓ₁ ∧ IsSmoothConvexClass 3 ℓ₂ ∧
      Optimization.IsSmoothStronglyConvex 1 (3 : WithTop ℝ) (fun w ↦ (ℓ₁ w : EReal)) ∧
      Optimization.IsSmoothStronglyConvex 1 (3 : WithTop ℝ) (fun w ↦ (ℓ₂ w : EReal)) ∧
      GameTheory.IsNashEquilibrium
        (fun i : Fin 2 ↦ fun p : Fin 2 → ℝ ↦
          if i = 0 then -((p 0) ^ 2 + p 0 * p 1 + (p 1) ^ 2)
          else -((p 0) ^ 2 - p 0 * p 1 + (p 1) ^ 2)) 0 ∧
      (∀ w : EuclideanSpace ℝ (Fin 2),
        (gradient ℓ₁ w).ofLp 0 = (g w).ofLp 0 ∧ (gradient ℓ₂ w).ofLp 1 = (g w).ofLp 1) ∧
      (¬ ∃ Φ : EuclideanSpace ℝ (Fin 2) → ℝ, Differentiable ℝ Φ ∧ gradient Φ = g) ∧
      (gameHessianSkew g 0 0 1 = 1 ∧ gameHessianSkew g 0 ≠ 0) := by
  intro ℓ₁ ℓ₂ g
  have hℓ₁_eq : ℓ₁ = fun u ↦
      1 * (u.ofLp 0) ^ 2 + 1 * (u.ofLp 0 * u.ofLp 1) + 1 * (u.ofLp 1) ^ 2 := by
    ext u; dsimp only [ℓ₁]; ring
  have hℓ₂_eq : ℓ₂ = fun u ↦
      1 * (u.ofLp 0) ^ 2 + (-1) * (u.ofLp 0 * u.ofLp 1) + 1 * (u.ofLp 1) ^ 2 := by
    ext u; dsimp only [ℓ₂]; ring
  have hcd1 : ContDiff ℝ 2 ℓ₁ := by
    have h0 := (coordCLM2 0).contDiff (n := 2)
    have h1 := (coordCLM2 1).contDiff (n := 2)
    exact ((h0.pow 2).add (h0.mul h1)).add (h1.pow 2)
  have hcd2 : ContDiff ℝ 2 ℓ₂ := by
    have h0 := (coordCLM2 0).contDiff (n := 2)
    have h1 := (coordCLM2 1).contDiff (n := 2)
    exact ((h0.pow 2).sub (h0.mul h1)).add (h1.pow 2)
  have hdiff1 : Differentiable ℝ ℓ₁ := hcd1.differentiable (by decide)
  have hdiff2 : Differentiable ℝ ℓ₂ := hcd2.differentiable (by decide)
  have hgrad1 : ∀ v : EuclideanSpace ℝ (Fin 2), gradient ℓ₁ v = WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then 2 * 1 * v.ofLp 0 + 1 * v.ofLp 1 else 1 * v.ofLp 0 + 2 * 1 * v.ofLp 1 := by
    intro v
    rw [hℓ₁_eq, (hasFDerivAt_quadratic2 1 1 1 v).hasGradientAt.gradient,
      LinearIsometryEquiv.symm_apply_apply]
  have hgrad2 : ∀ v : EuclideanSpace ℝ (Fin 2), gradient ℓ₂ v = WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then 2 * 1 * v.ofLp 0 + (-1) * v.ofLp 1
      else (-1) * v.ofLp 0 + 2 * 1 * v.ofLp 1 := by
    intro v
    rw [hℓ₂_eq, (hasFDerivAt_quadratic2 1 (-1) 1 v).hasGradientAt.gradient,
      LinearIsometryEquiv.symm_apply_apply]
  have hbreg1 : ∀ u v : EuclideanSpace ℝ (Fin 2),
      1 / 2 * ‖u - v‖ ^ 2 ≤ ℓ₁ u - ℓ₁ v - ⟪gradient ℓ₁ v, u - v⟫ ∧
        ℓ₁ u - ℓ₁ v - ⟪gradient ℓ₁ v, u - v⟫ ≤ 3 / 2 * ‖u - v‖ ^ 2 := by
    intro u v
    rw [hgrad1 v, hℓ₁_eq]
    exact quadratic2_bregman_bounds
      (fun x y ↦ by nlinarith [sq_nonneg (x + y)])
      (fun x y ↦ by nlinarith [sq_nonneg (x - y)]) u v
  have hbreg2 : ∀ u v : EuclideanSpace ℝ (Fin 2),
      1 / 2 * ‖u - v‖ ^ 2 ≤ ℓ₂ u - ℓ₂ v - ⟪gradient ℓ₂ v, u - v⟫ ∧
        ℓ₂ u - ℓ₂ v - ⟪gradient ℓ₂ v, u - v⟫ ≤ 3 / 2 * ‖u - v‖ ^ 2 := by
    intro u v
    rw [hgrad2 v, hℓ₂_eq]
    exact quadratic2_bregman_bounds
      (fun x y ↦ by nlinarith [sq_nonneg (x - y)])
      (fun x y ↦ by nlinarith [sq_nonneg (x + y)]) u v
  have hsc1 : Optimization.IsSmoothStronglyConvex 1 (3 : WithTop ℝ) (fun w ↦ (ℓ₁ w : EReal)) :=
    (isSmoothStronglyConvex_coe_iff_bregman (by norm_num) (by norm_num) hdiff1).2
      (fun x y ↦ by rw [norm_sub_rev x y]; exact hbreg1 y x)
  have hsc2 : Optimization.IsSmoothStronglyConvex 1 (3 : WithTop ℝ) (fun w ↦ (ℓ₂ w : EReal)) :=
    (isSmoothStronglyConvex_coe_iff_bregman (by norm_num) (by norm_num) hdiff2).2
      (fun x y ↦ by rw [norm_sub_rev x y]; exact hbreg2 y x)
  have hconv1 : ConvexOn ℝ Set.univ ℓ₁ :=
    (VariationalAnalysis.isStronglyConvexWith_coe_iff.1 hsc1.stronglyConvex).convexOn
      (fun r ↦ mul_nonneg (by norm_num) (sq_nonneg r))
  have hconv2 : ConvexOn ℝ Set.univ ℓ₂ :=
    (VariationalAnalysis.isStronglyConvexWith_coe_iff.1 hsc2.stronglyConvex).convexOn
      (fun r ↦ mul_nonneg (by norm_num) (sq_nonneg r))
  have hsm1 : IsSmoothConvexClass 3 ℓ₁ := by
    rw [isSmoothConvexClass_def]
    exact ⟨hconv1, hdiff1, fun x y ↦
      ⟨le_trans (by positivity : (0 : ℝ) ≤ 1 / 2 * ‖y - x‖ ^ 2) (hbreg1 y x).1,
        by rw [norm_sub_rev x y]; exact (hbreg1 y x).2⟩⟩
  have hsm2 : IsSmoothConvexClass 3 ℓ₂ := by
    rw [isSmoothConvexClass_def]
    exact ⟨hconv2, hdiff2, fun x y ↦
      ⟨le_trans (by positivity : (0 : ℝ) ≤ 1 / 2 * ‖y - x‖ ^ 2) (hbreg2 y x).1,
        by rw [norm_sub_rev x y]; exact (hbreg2 y x).2⟩⟩
  have hne : GameTheory.IsNashEquilibrium
      (fun i : Fin 2 ↦ fun p : Fin 2 → ℝ ↦
        if i = 0 then -((p 0) ^ 2 + p 0 * p 1 + (p 1) ^ 2)
        else -((p 0) ^ 2 - p 0 * p 1 + (p 1) ^ 2)) 0 := by
    rw [GameTheory.isNashEquilibrium_iff]
    intro i y
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Function.update_self, ne_eq, one_ne_zero,
        not_false_eq_true, Function.update_of_ne, Pi.zero_apply, mul_zero, add_zero,
        OfNat.ofNat_ne_zero, zero_pow, neg_zero, Left.neg_nonpos_iff]
      positivity
    · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, ne_eq, zero_ne_one,
        not_false_eq_true, Function.update_of_ne, Pi.zero_apply, Function.update_self,
        OfNat.ofNat_ne_zero, zero_pow, zero_mul, sub_zero, zero_add, neg_zero,
        Left.neg_nonpos_iff]
      positivity
  have hg_match : ∀ w : EuclideanSpace ℝ (Fin 2),
      (gradient ℓ₁ w).ofLp 0 = (g w).ofLp 0 ∧ (gradient ℓ₂ w).ofLp 1 = (g w).ofLp 1 := by
    intro w
    rw [hgrad1 w, hgrad2 w]
    refine ⟨?_, ?_⟩
    · simp [g]
    · simp [g]; ring
  have hno_pot : ¬ ∃ Φ : EuclideanSpace ℝ (Fin 2) → ℝ, Differentiable ℝ Φ ∧ gradient Φ = g := by
    rintro ⟨Φ, hΦdiff, hΦgrad⟩
    let mk2 : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun x y ↦ WithLp.toLp 2 ![x, y]
    let f : ℝ → ℝ → ℝ := fun x y ↦ Φ (mk2 x y) - (x ^ 2 + y ^ 2)
    have hdx : ∀ y x : ℝ, HasDerivAt (fun u ↦ f u y) y x := by
      intro y x
      have hline : (fun t : ℝ ↦ mk2 t y) = fun t : ℝ ↦ mk2 0 y + t • WithLp.toLp 2 ![1, 0] := by
        ext t i; fin_cases i <;> simp [mk2]
      have hcurve : HasDerivAt (fun t : ℝ ↦ mk2 t y) (WithLp.toLp 2 ![1, 0]) x := by
        rw [hline]
        simpa using ((hasDerivAt_id' x).smul_const (WithLp.toLp 2 ![1, 0])).const_add (mk2 0 y)
      have hfd := (hΦdiff (mk2 x y)).hasGradientAt.hasFDerivAt
      rw [hΦgrad] at hfd
      have hdΦ := (hfd.comp_hasDerivAt x hcurve).congr_deriv (show
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (g (mk2 x y)))
            (WithLp.toLp 2 ![1, 0]) = 2 * x + y from by
        rw [InnerProductSpace.toDual_apply_apply]
        simp [g, mk2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two])
      have hsub := (((hasDerivAt_id' x).pow 2).add_const (y ^ 2)).congr_deriv
        (by simp : (2 : ℝ) * x ^ (2 - 1) * 1 = 2 * x)
      convert hdΦ.sub hsub using 1
      · ext u; simp [f]
      · ring
    have hdy : ∀ x y : ℝ, HasDerivAt (fun v ↦ f x v) (-x) y := by
      intro x y
      have hline : (fun s : ℝ ↦ mk2 x s) = fun s : ℝ ↦ mk2 x 0 + s • WithLp.toLp 2 ![0, 1] := by
        ext s i; fin_cases i <;> simp [mk2]
      have hcurve : HasDerivAt (fun s : ℝ ↦ mk2 x s) (WithLp.toLp 2 ![0, 1]) y := by
        rw [hline]
        simpa using ((hasDerivAt_id' y).smul_const (WithLp.toLp 2 ![0, 1])).const_add (mk2 x 0)
      have hfd := (hΦdiff (mk2 x y)).hasGradientAt.hasFDerivAt
      rw [hΦgrad] at hfd
      have hdΦ := (hfd.comp_hasDerivAt y hcurve).congr_deriv (show
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (g (mk2 x y)))
            (WithLp.toLp 2 ![0, 1]) = 2 * y - x from by
        rw [InnerProductSpace.toDual_apply_apply]
        simp [g, mk2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two])
      have hsub := (((hasDerivAt_id' y).pow 2).const_add (x ^ 2)).congr_deriv
        (by simp : (2 : ℝ) * y ^ (2 - 1) * 1 = 2 * y)
      convert hdΦ.sub hsub using 1
      · ext v; simp [f]
      · ring
    have hbot : f 1 0 = f 0 0 :=
      is_const_of_deriv_eq_zero (fun u ↦ (hdx 0 u).differentiableAt)
        (fun u ↦ (hdx 0 u).deriv) 1 0
    have hleft : f 0 1 = f 0 0 :=
      is_const_of_deriv_eq_zero (fun v ↦ (hdy 0 v).differentiableAt)
        (fun v ↦ by simpa using (hdy 0 v).deriv) 1 0
    have htop : f 1 1 = f 0 1 + 1 := by
      have hd_zero : ∀ u : ℝ, deriv ((fun t : ℝ ↦ f t 1) - (fun t : ℝ ↦ f 0 1 + t)) u = 0 :=
        fun u ↦ by
          have h2 : HasDerivAt (fun t : ℝ ↦ f 0 1 + t) 1 u := by
            simpa using (hasDerivAt_id' u).const_add (f 0 1)
          simpa using ((hdx 1 u).sub h2).deriv
      have hc := is_const_of_deriv_eq_zero
        (fun u ↦ ((hdx 1 u).sub ((hasDerivAt_id' u).const_add (f 0 1))).differentiableAt)
        hd_zero 1 0
      simp only [Pi.sub_apply] at hc
      linarith
    have hright : f 1 1 = f 1 0 - 1 := by
      have hd_zero : ∀ v : ℝ, deriv ((fun s : ℝ ↦ f 1 s) - (fun s : ℝ ↦ f 1 0 - s)) v = 0 :=
        fun v ↦ by
          have h2 : HasDerivAt (fun s : ℝ ↦ f 1 0 - s) (-1) v := by
            simpa using (hasDerivAt_id' v).const_sub (f 1 0)
          simpa using ((hdy 1 v).sub h2).deriv
      have hc := is_const_of_deriv_eq_zero
        (fun v ↦ ((hdy 1 v).sub ((hasDerivAt_id' v).const_sub (f 1 0))).differentiableAt)
        hd_zero 1 0
      simp only [Pi.sub_apply] at hc
      linarith
    linarith
  have hskew : gameHessianSkew g 0 0 1 = 1 ∧ gameHessianSkew g 0 ≠ 0 := by
    let gLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := g
        map_add' := fun u v ↦ by
          ext i; fin_cases i <;> simp [g] <;> ring
        map_smul' := fun c u ↦ by
          ext i; fin_cases i <;> simp [g] <;> ring }
    have hfd : fderiv ℝ g 0 = gLM.toContinuousLinearMap :=
      gLM.toContinuousLinearMap.hasFDerivAt.fderiv
    have h01 : gameHessian g 0 0 1 = 1 := by
      rw [gameHessian_def, hfd, LinearMap.toMatrix_apply]
      change ((EuclideanSpace.basisFun (Fin 2) ℝ).repr
        (g (EuclideanSpace.basisFun (Fin 2) ℝ 1))) 0 = 1
      rw [EuclideanSpace.basisFun_repr]
      simp [g]
    have h10 : gameHessian g 0 1 0 = -1 := by
      rw [gameHessian_def, hfd, LinearMap.toMatrix_apply]
      change ((EuclideanSpace.basisFun (Fin 2) ℝ).repr
        (g (EuclideanSpace.basisFun (Fin 2) ℝ 0))) 1 = -1
      rw [EuclideanSpace.basisFun_repr]
      simp [g]
    have hskew01 : gameHessianSkew g 0 0 1 = 1 := by
      rw [gameHessianSkew_def]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul, h01, h10]
      norm_num
    refine ⟨hskew01, fun hzero ↦ ?_⟩
    have h00 : gameHessianSkew g 0 0 1 = 0 := by rw [hzero]; rfl
    linarith
  exact ⟨hcd1, hcd2, hsm1, hsm2, hsc1, hsc2, hne, hg_match, hno_pot, hskew⟩

end

end Papers.arxiv_2111_05508

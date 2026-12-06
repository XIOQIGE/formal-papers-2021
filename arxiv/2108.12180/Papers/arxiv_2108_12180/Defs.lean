module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Imomov, A. Meyliyev, "On application of
   slowly varying functions with remainder in the theory of Markov branching processes with mean
   one and infinite variance", arXiv:2108.12180, https://arxiv.org/abs/2108.12180, DOI:
   https://doi.org/10.37863/umzh.v73i8.684. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.Karamata
public import PaperLib.Probability.BranchingProcess.MarkovQProcess
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import Mathlib.Probability.CDF

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definitions and Remainder-Variation Framework for Critical Markov Branching Processes

This module defines the core mathematical predicates, generating-function parameters, Karamata
normalization functions, second-order drift integrals, and limiting Mittag-Leffler–stable mixture
laws used in our formalization of Imomov and Meyliyev's study of critical continuous-time Markov
branching processes with mean one and infinite variance.

## Main declarations

- `Papers.arxiv_2108_12180.HasSlowlyVaryingPGF`: representation `(1.5)` of the infinitesimal
  generating function $f(s) = (1 - s)^{1 + \nu} \mathcal{L}(1/(1 - s))$ on $[0, 1)$ with
  $0 < \nu < 1$ and $\mathcal{L}$ slowly varying at $+\infty$.
- `Papers.arxiv_2108_12180.lambdaFn`, `Papers.arxiv_2108_12180.HasRemainderRepresentation`:
  the auxiliary function $\Lambda(y) = y^\nu \mathcal{L}(1/y)$ and the Basic assumptions $[f_\nu]$
  and $[\Lambda_\delta]$ asserting $y \Lambda'(y) / \Lambda(y) = \nu + \delta(y)$ on $(0, 1]$ with
  $\delta$ continuous and $\delta(y) \to 0$ as $y \downarrow 0$.
- `Papers.arxiv_2108_12180.svRemainder`, `Papers.arxiv_2108_12180.svLogSlope`: the
  slow-variation remainder $\varrho(x) = \mathcal{L}(\lambda x)/\mathcal{L}(x) - 1$ (`(1.9)`) and
  logarithmic slope $\varepsilon(t) = -\delta(1/t)$ (`(1.10)`).
- `Papers.arxiv_2108_12180.karamataNormFn`, `Papers.arxiv_2108_12180.karamataParamNormFn`,
  `Papers.arxiv_2108_12180.secondOrderDrift`,
  `Papers.arxiv_2108_12180.secondOrderSurvivalDrift`: the slowly varying scaling function
  $\mathcal{N}(t) = \mathcal{L}(1/q(t))^{-1/\nu}$ (`(1.8)`, `(3.1)`), parametric factor
  $\mathcal{N}(t; s)$, and drift integrals $\mho(t; s)$ and $\mho(t)$.
- `Papers.arxiv_2108_12180.invariantPGF`, `Papers.arxiv_2108_12180.invariantSV`,
  `Papers.arxiv_2108_12180.scaledMQPCdf`, `Papers.arxiv_2108_12180.limitLaplace`,
  `Papers.arxiv_2108_12180.limitDensity`, `Papers.arxiv_2108_12180.limitMeasure`,
  `Papers.arxiv_2108_12180.limitCdf`: the Markov $Q$-process invariant generating function
  $\pi(s)$, normalized empirical distribution $D(t; x)$, limiting Laplace transform
  $\Psi(\theta) = (1 + \theta^\nu)^{-(1 + 1/\nu)}$, and limiting distribution $D(x)$.
- `Papers.arxiv_2108_12180.HasRemainderRepresentation.isKaramataRepresentation_L`,
  `Papers.arxiv_2108_12180.HasRemainderRepresentation.svRemainder_isBigO_delta`,
  `Papers.arxiv_2108_12180.HasRemainderRepresentation.lambdaFn_eq_of_delta_eq`: Karamata integral
  representation `(1.10)`, remainder estimate `(1.11)`, and closed-form ODE solution when
  $\delta = \Lambda$ (`(1.12)`).

## Source correspondence

- `main.tex`: `(1.5)`, `[f_\nu]`, `[\Lambda_\delta]`, `(1.9)`,
  `(1.10)`, `(1.11)`, `(1.12)`, Remark, `(1.21)`, and Laplace transform
  `\Psi(\theta)`.

## Formalization notes

None in definitions; see `Papers/arxiv_2108_12180/README.md` (`## Formalization Notes`) for
statement discrepancies in Theorems 1, 2, and 4.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_12180

/-! ### 1. Regular-variation and remainder predicates on infinitesimal generating functions -/

/-- Condition `(1.5)` for a critical Markov branching intensity sequence `a`: on `[0, 1)`, the
infinitesimal generating function factors as $f(s) = (1 - s)^{1 + \nu} \mathcal{L}(1/(1 - s))$
with $0 < \nu < 1$ and $\mathcal{L}$ continuous, positive on $[1, \infty)$, and slowly varying at
$+\infty$. -/
class HasSlowlyVaryingPGF (a : ℕ → ℝ) (ν : ℝ) (L : ℝ → ℝ) : Prop where
  /-- Positivity of the regular-variation parameter `ν > 0`. -/
  nu_pos : 0 < ν
  /-- Strict upper bound `ν < 1` (infinite offspring variance). -/
  nu_lt_one : ν < 1
  /-- Slow variation of `L` at `+∞` in the sense of Karamata. -/
  isSlowlyVarying_L : IsSlowlyVarying L
  /-- Continuity of `L` on `[1, ∞)`. -/
  continuousOn_L : ContinuousOn L (Ici (1 : ℝ))
  /-- Strict positivity of `L` on `[1, ∞)`. -/
  L_pos : ∀ x ≥ (1 : ℝ), 0 < L x
  /-- Generating-function factorization `(1.5)` on `[0, 1)`. -/
  infinitesimalPGF_eq : ∀ s ∈ Ico (0 : ℝ) 1,
    infinitesimalPGF a s = (1 - s) ^ (1 + ν) * L (1 / (1 - s))

/-- Characterization of `HasSlowlyVaryingPGF` by its defining conditions. -/
@[simp, grind =]
theorem hasSlowlyVaryingPGF_iff (a : ℕ → ℝ) (ν : ℝ) (L : ℝ → ℝ) :
    HasSlowlyVaryingPGF a ν L ↔
      0 < ν ∧ ν < 1 ∧ IsSlowlyVarying L ∧ ContinuousOn L (Ici (1 : ℝ)) ∧
      (∀ x ≥ (1 : ℝ), 0 < L x) ∧
      ∀ s ∈ Ico (0 : ℝ) 1, infinitesimalPGF a s = (1 - s) ^ (1 + ν) * L (1 / (1 - s)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Auxiliary function $\Lambda(y) = y^\nu \mathcal{L}(1/y)$ for $y \in (0, 1]$. -/
def lambdaFn (ν : ℝ) (L : ℝ → ℝ) (y : ℝ) : ℝ :=
  y ^ ν * L (1 / y)

/-- Definitional unfolding of `lambdaFn`. -/
theorem lambdaFn_def (ν : ℝ) (L : ℝ → ℝ) (y : ℝ) :
    lambdaFn ν L y = y ^ ν * L (1 / y) := rfl

/-- Basic assumptions $[f_\nu]$ and $[\Lambda_\delta]$:
`HasSlowlyVaryingPGF` together with differentiability of $\Lambda(y) = y^\nu \mathcal{L}(1/y)$ on
$(0, 1]$ satisfying $y \Lambda'(y) / \Lambda(y) = \nu + \delta(y)$, where $\delta$ is continuous
on $(0, 1]$ and tends to $0$ as $y \downarrow 0$. -/
class HasRemainderRepresentation (a : ℕ → ℝ) (ν : ℝ) (L δ : ℝ → ℝ) : Prop
    extends HasSlowlyVaryingPGF a ν L where
  /-- Differential identity `[\Lambda_\delta]` on `(0, 1]`. -/
  hasDerivAt_lambdaFn : ∀ y ∈ Ioc (0 : ℝ) 1,
    HasDerivAt (lambdaFn ν L) (lambdaFn ν L y * (ν + δ y) / y) y
  /-- Continuity of the remainder function `δ` on `(0, 1]`. -/
  continuousOn_delta : ContinuousOn δ (Ioc (0 : ℝ) 1)
  /-- Vanishing of `δ(y)` as `y ↓ 0`. -/
  tendsto_delta_nhdsGT_zero : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- Characterization of `HasRemainderRepresentation` by its defining axioms. -/
@[simp, grind =]
theorem hasRemainderRepresentation_iff (a : ℕ → ℝ) (ν : ℝ) (L δ : ℝ → ℝ) :
    HasRemainderRepresentation a ν L δ ↔
      HasSlowlyVaryingPGF a ν L ∧
      (∀ y ∈ Ioc (0 : ℝ) 1, HasDerivAt (lambdaFn ν L) (lambdaFn ν L y * (ν + δ y) / y) y) ∧
      ContinuousOn δ (Ioc (0 : ℝ) 1) ∧ Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  ⟨fun h ↦ ⟨h.toHasSlowlyVaryingPGF, h.hasDerivAt_lambdaFn, h.continuousOn_delta,
      h.tendsto_delta_nhdsGT_zero⟩,
    fun ⟨_, h2, h3, h4⟩ ↦ ⟨h2, h3, h4⟩⟩

/-! ### 2. Remainder functions, Karamata scaling, drift integrals, and limiting distributions -/

/-- Slow-variation remainder $\varrho(x) = \mathcal{L}(\lambda x)/\mathcal{L}(x) - 1$ (`(1.9)`). -/
def svRemainder (L : ℝ → ℝ) (lam x : ℝ) : ℝ :=
  L (lam * x) / L x - 1

/-- Definitional unfolding of `svRemainder`. -/
theorem svRemainder_def (L : ℝ → ℝ) (lam x : ℝ) :
    svRemainder L lam x = L (lam * x) / L x - 1 := rfl

/-- Logarithmic derivative weight $\varepsilon(t) = -\delta(1/t)$ in Karamata's representation
`(1.10)`. -/
def svLogSlope (δ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -δ (1 / t)

/-- Definitional unfolding of `svLogSlope`. -/
theorem svLogSlope_def (δ : ℝ → ℝ) (t : ℝ) :
    svLogSlope δ t = -δ (1 / t) := rfl

/-- Slowly varying scaling function $\mathcal{N}(t) = \mathcal{L}(1/q(t))^{-1/\nu}$
(`(1.7)`–`(1.8)`, `(3.1)`). -/
def karamataNormFn (P : ℝ → ℕ → Measure ℕ) (ν : ℝ) (L : ℝ → ℝ) (t : ℝ) : ℝ :=
  (L (1 / mbpSurvivalProb P t)) ^ (-(1 / ν))

/-- Definitional unfolding of `karamataNormFn`. -/
theorem karamataNormFn_def (P : ℝ → ℕ → Measure ℕ) (ν : ℝ) (L : ℝ → ℝ) (t : ℝ) :
    karamataNormFn P ν L t = (L (1 / mbpSurvivalProb P t)) ^ (-(1 / ν)) := rfl

/-- Parametric slowly varying function $\mathcal{N}(t; s) = \mathcal{L}(1/R(t; s))^{-1/\nu}$
(`(3.3)`). -/
def karamataParamNormFn (P : ℝ → ℕ → Measure ℕ) (ν : ℝ) (L : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (L (1 / mbpSurvivalPGF P t s)) ^ (-(1 / ν))

/-- Definitional unfolding of `karamataParamNormFn`. -/
theorem karamataParamNormFn_def (P : ℝ → ℕ → Measure ℕ) (ν : ℝ) (L : ℝ → ℝ) (t s : ℝ) :
    karamataParamNormFn P ν L t s = (L (1 / mbpSurvivalPGF P t s)) ^ (-(1 / ν)) := rfl

/-- Second-order drift integral $\mho(t; s) = \int_0^t \delta(R(u; s))\,du$. -/
def secondOrderDrift (P : ℝ → ℕ → Measure ℕ) (δ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, δ (mbpSurvivalPGF P u s)

/-- Definitional unfolding of `secondOrderDrift`. -/
theorem secondOrderDrift_def (P : ℝ → ℕ → Measure ℕ) (δ : ℝ → ℝ) (t s : ℝ) :
    secondOrderDrift P δ t s = ∫ u in (0 : ℝ)..t, δ (mbpSurvivalPGF P u s) := rfl

/-- Survival drift integral $\mho(t) = \mho(t; 0) = \int_0^t \delta(q(u))\,du$. -/
def secondOrderSurvivalDrift (P : ℝ → ℕ → Measure ℕ) (δ : ℝ → ℝ) (t : ℝ) : ℝ :=
  secondOrderDrift P δ t 0

/-- Definitional unfolding of `secondOrderSurvivalDrift`. -/
theorem secondOrderSurvivalDrift_def (P : ℝ → ℕ → Measure ℕ) (δ : ℝ → ℝ) (t : ℝ) :
    secondOrderSurvivalDrift P δ t = secondOrderDrift P δ t 0 := rfl

/-- Generating function $\pi(s) = \sum_{j=0}^\infty \pi_j s^j$ of the invariant measure of the
Markov $Q$-process (`(1.20)`–`(1.21)`). -/
def invariantPGF (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' j : ℕ, mqpInvariantCoeff a j * s ^ j

/-- Definitional unfolding of `invariantPGF`. -/
theorem invariantPGF_def (a : ℕ → ℝ) (s : ℝ) :
    invariantPGF a s = ∑' j : ℕ, mqpInvariantCoeff a j * s ^ j := rfl

/-- Reciprocal slowly varying function $\mathcal{L}_\pi(x) = \mathcal{L}(x)^{-1}$ (`(1.21)`). -/
def invariantSV (L : ℝ → ℝ) (x : ℝ) : ℝ :=
  (L x)⁻¹

/-- Definitional unfolding of `invariantSV`. -/
theorem invariantSV_def (L : ℝ → ℝ) (x : ℝ) :
    invariantSV L x = (L x)⁻¹ := rfl

/-- Empirical cumulative distribution function $D(t; x) = \mathbb{P}_1(q(t) W(t) \le x)$ of the
normalized Markov $Q$-process. -/
def scaledMQPCdf (P : ℝ → ℕ → Measure ℕ) (t x : ℝ) : ℝ :=
  cdf ((mbpQProcessMeasure P t 1).map (fun j : ℕ ↦ mbpSurvivalProb P t * (j : ℝ))) x

/-- Definitional unfolding of `scaledMQPCdf`. -/
theorem scaledMQPCdf_def (P : ℝ → ℕ → Measure ℕ) (t x : ℝ) :
    scaledMQPCdf P t x =
      cdf ((mbpQProcessMeasure P t 1).map (fun j : ℕ ↦ mbpSurvivalProb P t * (j : ℝ))) x := rfl

/-- Limiting Laplace transform $\Psi(\theta) = (1 + \theta^\nu)^{-(1 + 1/\nu)}$.
-/
def limitLaplace (ν θ : ℝ) : ℝ :=
  (1 + θ ^ ν) ^ (-(1 + 1 / ν))

/-- Definitional unfolding of `limitLaplace`. -/
theorem limitLaplace_def (ν θ : ℝ) :
    limitLaplace ν θ = (1 + θ ^ ν) ^ (-(1 + 1 / ν)) := rfl

/-- Probability density of the limiting distribution $D(x)$, constructed as the
$\mathrm{Gamma}(1 + 1/\nu, 1)$ scale mixture of the positive $\nu$-stable subordinator density
$s \mapsto \text{stableSubDensity}(2\nu, t, s)$ so that its Laplace transform is
$(1 + \theta^\nu)^{-(1 + 1/\nu)}$. -/
def limitDensity (ν s : ℝ) : ℝ :=
  if 0 < s then
    ∫ t in Ioi (0 : ℝ),
      (Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) * Real.exp (-t) * stableSubDensity (2 * ν) t s
  else 0

/-- Definitional unfolding of `limitDensity`. -/
theorem limitDensity_def (ν s : ℝ) :
    limitDensity ν s =
      if 0 < s then
        ∫ t in Ioi (0 : ℝ),
          (Real.Gamma (1 + 1 / ν))⁻¹ * t ^ (1 / ν) * Real.exp (-t) * stableSubDensity (2 * ν) t s
      else 0 := rfl

/-- Limiting probability measure on $\mathbb{R}$ with density `limitDensity ν`. -/
def limitMeasure (ν : ℝ) : Measure ℝ :=
  volume.withDensity (fun s : ℝ ↦ ENNReal.ofReal (limitDensity ν s))

/-- Definitional unfolding of `limitMeasure`. -/
theorem limitMeasure_def (ν : ℝ) :
    limitMeasure ν = volume.withDensity (fun s : ℝ ↦ ENNReal.ofReal (limitDensity ν s)) := rfl

/-- Limiting cumulative distribution function $D(x)$. -/
def limitCdf (ν x : ℝ) : ℝ :=
  cdf (limitMeasure ν) x

/-- Definitional unfolding of `limitCdf`. -/
theorem limitCdf_def (ν x : ℝ) :
    limitCdf ν x = cdf (limitMeasure ν) x := rfl

end Papers.arxiv_2108_12180

end

end

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_12180

/-! ### 3. Basic identities for `HasSlowlyVaryingPGF` and `HasRemainderRepresentation` -/

section BasicProperties

/-- Evaluation of `lambdaFn` on `(0, 1]`. -/
@[simp, grind =]
theorem lambdaFn_apply (ν : ℝ) (L : ℝ → ℝ) (y : ℝ) :
    lambdaFn ν L y = y ^ ν * L (1 / y) := rfl

/-- Strict positivity of `lambdaFn ν L y` on `(0, 1]` under `HasSlowlyVaryingPGF`. -/
theorem HasSlowlyVaryingPGF.lambdaFn_pos {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (h : HasSlowlyVaryingPGF a ν L) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    0 < lambdaFn ν L y := by
  rw [lambdaFn_def]
  exact mul_pos (Real.rpow_pos_of_pos hy0 ν) (h.L_pos (1 / y) (one_le_one_div hy0 hy1))

/-- Non-vanishing of `lambdaFn ν L y` on `(0, 1]` under `HasSlowlyVaryingPGF`. -/
theorem HasSlowlyVaryingPGF.lambdaFn_ne_zero {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (h : HasSlowlyVaryingPGF a ν L) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    lambdaFn ν L y ≠ 0 :=
  (h.lambdaFn_pos hy0 hy1).ne'

/-- Continuity of `lambdaFn ν L` on `(0, 1]` under `HasSlowlyVaryingPGF`. -/
theorem HasSlowlyVaryingPGF.continuousOn_lambdaFn {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (h : HasSlowlyVaryingPGF a ν L) : ContinuousOn (lambdaFn ν L) (Ioc (0 : ℝ) 1) := by
  refine (ContinuousOn.rpow_const continuousOn_id fun y hy ↦
    Or.inl (mem_Ioc.mp hy).1.ne').mul ?_
  refine h.continuousOn_L.comp
    (continuousOn_const.div continuousOn_id fun y hy ↦ (mem_Ioc.mp hy).1.ne') ?_
  intro y hy
  rcases mem_Ioc.mp hy with ⟨hy0, hy1⟩
  exact one_le_one_div hy0 hy1

/-- Reformulation `[f_\nu]`: $f(1 - y) = y \Lambda(y)$ for $y \in (0, 1]$. -/
theorem HasSlowlyVaryingPGF.infinitesimalPGF_one_sub {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (h : HasSlowlyVaryingPGF a ν L) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    infinitesimalPGF a (1 - y) = y * lambdaFn ν L y := by
  have hs : 1 - y ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [h.infinitesimalPGF_eq (1 - y) hs, sub_sub_cancel, lambdaFn_def,
    Real.rpow_add hy0, Real.rpow_one, mul_assoc]

/-- Reformulation $f(s) = (1 - s) \Lambda(1 - s)$ for $s \in [0, 1)$. -/
theorem HasSlowlyVaryingPGF.infinitesimalPGF_eq_one_sub_mul_lambdaFn {a : ℕ → ℝ} {ν : ℝ}
    {L : ℝ → ℝ} (h : HasSlowlyVaryingPGF a ν L) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    infinitesimalPGF a s = (1 - s) * lambdaFn ν L (1 - s) := by
  have hy := h.infinitesimalPGF_one_sub (sub_pos.mpr hs1) (by linarith)
  rwa [sub_sub_cancel] at hy

/-- Normalization $\Lambda(1) = \mathcal{L}(1) = a_0$. -/
theorem HasSlowlyVaryingPGF.lambdaFn_one {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (h : HasSlowlyVaryingPGF a ν L) : lambdaFn ν L 1 = a 0 := by
  have h1 := h.infinitesimalPGF_one_sub zero_lt_one le_rfl
  rw [sub_self, one_mul, infinitesimalPGF_zero] at h1
  exact h1.symm

/-- Normalization $\mathcal{L}(1) = a_0$. -/
theorem HasSlowlyVaryingPGF.L_one {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (h : HasSlowlyVaryingPGF a ν L) : L 1 = a 0 := by
  have h1 := h.lambdaFn_one
  rw [lambdaFn_def, Real.one_rpow, one_mul, div_one] at h1
  exact h1

/-- Strict positivity of `a 0` under `HasSlowlyVaryingPGF`. -/
theorem HasSlowlyVaryingPGF.a_zero_pos {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (h : HasSlowlyVaryingPGF a ν L) : 0 < a 0 := by
  rw [← h.L_one]
  exact h.L_pos 1 le_rfl

/-- Inverse formula $\mathcal{L}(x) = x^\nu \Lambda(1/x)$ for $x \ge 1$. -/
theorem L_eq_rpow_mul_lambdaFn (ν : ℝ) (L : ℝ → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    L x = x ^ ν * lambdaFn ν L (1 / x) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [lambdaFn_def, one_div_one_div, ← mul_assoc,
    ← Real.mul_rpow hx0.le (one_div_nonneg.mpr hx0.le),
    mul_one_div_cancel hx0.ne', Real.one_rpow, one_mul]

/-- Differentiability of `L` on `[1, ∞)` under `HasRemainderRepresentation`, with
$\mathcal{L}'(x) = \mathcal{L}(x) \varepsilon(x) / x$. -/
theorem HasRemainderRepresentation.hasDerivAt_L {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (h : HasRemainderRepresentation a ν L δ) {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt L (L x * svLogSlope δ x / x) x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy : 1 / x ∈ Ioc (0 : ℝ) 1 := ⟨one_div_pos.mpr hx0, (div_le_one hx0).mpr hx⟩
  have hL_eq : L =ᶠ[𝓝 x] fun u : ℝ ↦ u ^ ν * lambdaFn ν L (1 / u) := by
    filter_upwards [eventually_gt_nhds (by linarith : (0 : ℝ) < x)] with u hu
    rw [lambdaFn_def, one_div_one_div, ← mul_assoc,
      ← Real.mul_rpow hu.le (one_div_nonneg.mpr hu.le), mul_one_div_cancel hu.ne',
      Real.one_rpow, one_mul]
  have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ ν) (ν * x ^ (ν - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have hd_inv : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) / u) (-(x ^ 2)⁻¹) x := by
    simpa [one_div] using hasDerivAt_inv hx0.ne'
  have hd_comp : HasDerivAt (fun u : ℝ ↦ lambdaFn ν L (1 / u))
      ((lambdaFn ν L (1 / x) * (ν + δ (1 / x)) / (1 / x)) * (-(x ^ 2)⁻¹)) x :=
    (h.hasDerivAt_lambdaFn (1 / x) hy).comp x hd_inv
  have hd_prod := hd_pow.mul hd_comp
  refine (hd_prod.congr_of_eventuallyEq hL_eq).congr_deriv ?_
  have hLx : L x = x ^ ν * lambdaFn ν L (1 / x) := L_eq_rpow_mul_lambdaFn ν L hx
  rw [hLx, svLogSlope_def]
  have hpow : x ^ (ν - 1) = x ^ ν / x := Real.rpow_sub_one hx0.ne' ν
  rw [hpow]
  field_simp [hx0.ne']
  ring

/-- Continuity of `svLogSlope δ` on `[1, ∞)` under `HasRemainderRepresentation`. -/
theorem HasRemainderRepresentation.continuousOn_svLogSlope {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (h : HasRemainderRepresentation a ν L δ) : ContinuousOn (svLogSlope δ) (Ici (1 : ℝ)) := by
  refine (h.continuousOn_delta.comp (continuousOn_const.div continuousOn_id fun x hx ↦
    (zero_lt_one.trans_le (mem_Ici.mp hx)).ne') fun x hx ↦ ?_).neg
  have hx1 : 1 ≤ x := mem_Ici.mp hx
  exact ⟨one_div_pos.mpr (zero_lt_one.trans_le hx1),
    (div_le_one (zero_lt_one.trans_le hx1)).mpr hx1⟩

/-- Vanishing of `svLogSlope δ t` as `t → ∞`. -/
theorem HasRemainderRepresentation.tendsto_svLogSlope_atTop {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (h : HasRemainderRepresentation a ν L δ) : Tendsto (svLogSlope δ) atTop (𝓝 0) := by
  have hinv : Tendsto (fun t : ℝ ↦ (1 : ℝ) / t) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact one_div_pos.mpr ht
  have hcomp : Tendsto (fun t : ℝ ↦ -δ (1 / t)) atTop (𝓝 0) := by
    simpa using (h.tendsto_delta_nhdsGT_zero.comp hinv).neg
  exact hcomp

/-- Karamata integral representation `(1.10)`:
$\mathcal{L}(x) = a_0 \exp \int_1^x \frac{\varepsilon(t)}{t}\,dt$ for all $x \ge 1$. -/
theorem HasRemainderRepresentation.L_eq_a_zero_mul_exp_integral {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (h : HasRemainderRepresentation a ν L δ) {x : ℝ} (hx : 1 ≤ x) :
    L x = a 0 * Real.exp (∫ t in (1 : ℝ)..x, svLogSlope δ t / t) := by
  have h_int : ∀ u ∈ uIcc (1 : ℝ) x,
      HasDerivAt (fun z : ℝ ↦ Real.log (L z)) (svLogSlope δ u / u) u := by
    intro u hu
    rw [uIcc_of_le hx] at hu
    have hu1 : 1 ≤ u := hu.1
    have hu0 : 0 < u := zero_lt_one.trans_le hu1
    have hLu : 0 < L u := h.L_pos u hu1
    refine ((h.hasDerivAt_L hu1).log hLu.ne').congr_deriv ?_
    field_simp [hu0.ne', hLu.ne']
  have h_cont : ContinuousOn (fun t : ℝ ↦ svLogSlope δ t / t) (uIcc (1 : ℝ) x) := by
    rw [uIcc_of_le hx]
    refine (h.continuousOn_svLogSlope.mono Icc_subset_Ici_self).div continuousOn_id fun t ht ↦ ?_
    exact (zero_lt_one.trans_le (mem_Icc.mp ht).1).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h_int h_cont.intervalIntegrable
  rw [h.L_one] at hftc
  have hexp := congrArg Real.exp hftc
  rw [Real.exp_sub, Real.exp_log (h.L_pos x hx), Real.exp_log h.a_zero_pos] at hexp
  have heq := (eq_div_iff h.a_zero_pos.ne').mp hexp
  linarith [mul_comm (Real.exp (∫ t in (1 : ℝ)..x, svLogSlope δ t / t)) (a 0)]

/-- Full `IsKaramataRepresentation` witness `(1.10)` for `L` on `[1, ∞)`. -/
theorem HasRemainderRepresentation.isKaramataRepresentation_L {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (h : HasRemainderRepresentation a ν L δ) :
    IsKaramataRepresentation L (fun _ ↦ a 0) (indicator (Ici (1 : ℝ)) (svLogSlope δ)) 1 (a 0) := by
  refine ⟨zero_lt_one, h.a_zero_pos, tendsto_const_nhds, ?_, ?_, ?_, ?_⟩
  · have hcont_all : Continuous (fun t : ℝ ↦ -δ (1 / max t 1)) := by
      refine Continuous.neg (h.continuousOn_delta.comp_continuous ?_ fun t ↦ ?_)
      · exact continuous_const.div (continuous_id.max continuous_const) fun t ↦
          (zero_lt_one.trans_le (le_max_right t 1)).ne'
      · have hm1 : 1 ≤ max t 1 := le_max_right t 1
        exact ⟨one_div_pos.mpr (zero_lt_one.trans_le hm1),
          (div_le_one (zero_lt_one.trans_le hm1)).mpr hm1⟩
    have heq_ind : indicator (Ici (1 : ℝ)) (svLogSlope δ) =
        indicator (Ici (1 : ℝ)) (fun t : ℝ ↦ -δ (1 / max t 1)) := by
      ext t
      by_cases ht : t ∈ Ici (1 : ℝ)
      · simp [ht, svLogSlope_def, max_eq_left (mem_Ici.mp ht)]
      · simp [ht]
    rw [heq_ind]
    exact hcont_all.measurable.indicator measurableSet_Ici
  · obtain ⟨B, hB⟩ := (h.tendsto_svLogSlope_atTop.eventually
      (Metric.ball_mem_nhds 0 zero_lt_one)).exists_forall_of_atTop
    have hcomp : IsCompact (Icc (1 : ℝ) (max 1 B)) := isCompact_Icc
    obtain ⟨M₀, hM₀⟩ := hcomp.bddAbove_image
      (h.continuousOn_svLogSlope.norm.mono (Icc_subset_Ici_self))
    refine ⟨max M₀ 1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    change |(Ici (1 : ℝ)).indicator (svLogSlope δ) t| ≤ max M₀ 1
    rw [indicator_of_mem ht]
    rcases le_or_gt t (max 1 B) with hle | hgt
    · exact (hM₀ ⟨t, ⟨ht, hle⟩, rfl⟩).trans (le_max_left _ _)
    · have hlt := hB t ((le_max_right 1 B).trans hgt.le)
      rw [Real.dist_eq, sub_zero] at hlt
      exact hlt.le.trans (le_max_right _ _)
  · refine (h.tendsto_svLogSlope_atTop.congr' ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact (indicator_of_mem ht (svLogSlope δ)).symm
  · intro x hx
    rw [h.L_eq_a_zero_mul_exp_integral hx]
    congr 2
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht
    rw [indicator_of_mem ht.1]

/-- Integral representation of the slow-variation remainder `(1.9)`–`(1.10)`: for every
$\lambda > 0$ and $x \ge \max(1, \lambda^{-1})$,
$\varrho(x) = \exp\!\left(\int_x^{\lambda x} \frac{\varepsilon(t)}{t}\,dt\right) - 1$. -/
theorem HasRemainderRepresentation.svRemainder_eq_exp_integral {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (h : HasRemainderRepresentation a ν L δ) {x lam : ℝ} (hx1 : 1 ≤ x) (hxlam : 1 ≤ lam * x) :
    svRemainder L lam x = Real.exp (∫ t in x..(lam * x), svLogSlope δ t / t) - 1 := by
  rw [svRemainder_def, h.L_eq_a_zero_mul_exp_integral hxlam, h.L_eq_a_zero_mul_exp_integral hx1,
    mul_div_mul_left _ _ h.a_zero_pos.ne', ← Real.exp_sub]
  have hcont : ContinuousOn (fun t : ℝ ↦ svLogSlope δ t / t) (Ici (1 : ℝ)) :=
    h.continuousOn_svLogSlope.div continuousOn_id fun t ht ↦
      (zero_lt_one.trans_le (mem_Ici.mp ht)).ne'
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ svLogSlope δ t / t) volume 1 x :=
    (hcont.mono (uIcc_of_le hx1 ▸ Icc_subset_Ici_self)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ svLogSlope δ t / t) volume x (lam * x) := by
    refine (hcont.mono fun t ht ↦ ?_).intervalIntegrable
    exact (le_min hx1 hxlam).trans ht.1
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_cancel_left]

/-- Remainder estimate `(1.11)`: if $|\delta(1/t)| \le C |\delta(1/x)|$
uniformly on $t \in [\min(x, \lambda x), \max(x, \lambda x)]$ for large $x$, then
$\varrho(x) = \mathcal{O}(\delta(1/x))$ as $x \to \infty$. -/
theorem HasRemainderRepresentation.svRemainder_isBigO_delta {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (h : HasRemainderRepresentation a ν L δ) {lam C : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C)
    (hdom : ∀ᶠ x : ℝ in atTop, ∀ t ∈ uIcc x (lam * x), |δ (1 / t)| ≤ C * |δ (1 / x)|) :
    svRemainder L lam =O[atTop] fun x : ℝ ↦ δ (1 / x) := by
  let K := C * (|lam - 1| / min 1 lam)
  have hK0 : 0 ≤ K := mul_nonneg hC (div_nonneg (abs_nonneg _) (le_min zero_le_one hlam.le))
  rw [isBigO_iff]
  refine ⟨2 * K, ?_⟩
  have hev_small : ∀ᶠ x : ℝ in atTop, K * |δ (1 / x)| ≤ 1 := by
    by_cases h0 : K = 0
    · exact Eventually.of_forall fun x ↦ by simp [h0]
    · have hpos : 0 < K := lt_of_le_of_ne hK0 (Ne.symm h0)
      filter_upwards [h.tendsto_svLogSlope_atTop.eventually
        (Metric.ball_mem_nhds 0 (inv_pos.mpr hpos))] with x hx
      rw [Real.dist_eq, sub_zero, svLogSlope_def, abs_neg] at hx
      calc K * |δ (1 / x)| ≤ K * K⁻¹ := mul_le_mul_of_nonneg_left hx.le hpos.le
        _ = 1 := mul_inv_cancel₀ hpos.ne'
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 / lam),
    hev_small, hdom] with x hx1 hxlam hsmall hxdom
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hlamx1 : 1 ≤ lam * x := by
    have := (div_le_iff₀' hlam).mp hxlam
    linarith
  have hmin_pos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have hmin_x : min x (lam * x) = min 1 lam * x := by
    rcases le_or_gt 1 lam with h1 | h1
    · rw [min_eq_left h1, min_eq_left (le_mul_of_one_le_left hx0.le h1), one_mul]
    · rw [min_eq_right h1.le, min_eq_right (mul_le_of_le_one_left hx0.le h1.le)]
  have habs_int : |∫ t in x..(lam * x), svLogSlope δ t / t| ≤ K * |δ (1 / x)| := by
    have hbound_const : ∀ t ∈ uIoc x (lam * x),
        ‖svLogSlope δ t / t‖ ≤ C * |δ (1 / x)| / (min 1 lam * x) := by
      intro t ht
      have ht_mem : t ∈ uIcc x (lam * x) := uIoc_subset_uIcc ht
      have ht_ge : min 1 lam * x ≤ t := hmin_x ▸ ht_mem.1
      have ht0 : 0 < t := (mul_pos hmin_pos hx0).trans_le ht_ge
      rw [Real.norm_eq_abs, abs_div, svLogSlope_def, abs_neg, abs_of_pos ht0]
      exact div_le_div₀ (mul_nonneg hC (abs_nonneg _)) (hxdom t ht_mem)
        (mul_pos hmin_pos hx0) ht_ge
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound_const
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans_eq ?_
    have hdiff : |lam * x - x| = |lam - 1| * x := by
      have : lam * x - x = (lam - 1) * x := by ring
      rw [this, abs_mul, abs_of_pos hx0]
    rw [hdiff]
    dsimp only [K]
    field_simp [hx0.ne', hmin_pos.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, h.svRemainder_eq_exp_integral hx1 hlamx1]
  have hexp_bound := Real.abs_exp_sub_one_le (habs_int.trans hsmall)
  calc |Real.exp (∫ t in x..(lam * x), svLogSlope δ t / t) - 1|
      ≤ 2 * |∫ t in x..(lam * x), svLogSlope δ t / t| := hexp_bound
    _ ≤ 2 * (K * |δ (1 / x)|) := mul_le_mul_of_nonneg_left habs_int zero_le_two
    _ = 2 * K * |δ (1 / x)| := by ring

/-- Closed-form solution of `[f_\nu]` and `[\Lambda_\delta]` under `(1.12)` ($\delta = \Lambda$):
$\Lambda(y) = \frac{\nu a_0 y^\nu}{\nu + a_0(1 - y^\nu)}$ for all $y \in (0, 1]$. -/
theorem HasRemainderRepresentation.lambdaFn_eq_of_delta_eq {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    lambdaFn ν L y = ν * a 0 * y ^ ν / (ν + a 0 * (1 - y ^ ν)) := by
  have hν0 : 0 < ν := h.nu_pos
  have ha0 : 0 < a 0 := h.a_zero_pos
  have h_ode : ∀ u ∈ Icc y 1,
      HasDerivAt (fun z : ℝ ↦ (ν / lambdaFn ν L z + 1) * z ^ ν) 0 u := by
    intro u hu
    have hu0 : 0 < u := hy0.trans_le hu.1
    have hu1 : u ≤ 1 := hu.2
    have hLu : 0 < lambdaFn ν L u := h.lambdaFn_pos hu0 hu1
    have hd_lam := h.hasDerivAt_lambdaFn u ⟨hu0, hu1⟩
    rw [hδ u ⟨hu0, hu1⟩] at hd_lam
    have hd_inv : HasDerivAt (fun z : ℝ ↦ ν / lambdaFn ν L z + 1)
        (-ν * (lambdaFn ν L u * (ν + lambdaFn ν L u) / u) / (lambdaFn ν L u) ^ 2) u := by
      have h1 : HasDerivAt (fun z : ℝ ↦ ν * (lambdaFn ν L z)⁻¹ + 1)
          (ν * (-(lambdaFn ν L u * (ν + lambdaFn ν L u) / u) / (lambdaFn ν L u) ^ 2)) u :=
        ((hd_lam.inv hLu.ne').const_mul ν).add_const 1
      refine h1.congr_deriv ?_
      field_simp [hLu.ne', hu0.ne']
    have hd_pow : HasDerivAt (fun z : ℝ ↦ z ^ ν) (ν * u ^ (ν - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu0.ne')
    refine (hd_inv.mul hd_pow).congr_deriv ?_
    have hpow : u ^ (ν - 1) = u ^ ν / u := Real.rpow_sub_one hu0.ne' ν
    rw [hpow]
    field_simp [hu0.ne', hLu.ne']
    ring
  have h_const : (ν / lambdaFn ν L y + 1) * y ^ ν =
      (ν / lambdaFn ν L 1 + 1) * (1 : ℝ) ^ ν := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz ↦ h_ode z (uIcc_of_le hy1 ▸ hz))
      (intervalIntegrable_const (c := (0 : ℝ)))
    simp only [intervalIntegral.integral_zero] at hftc
    linarith
  rw [h.lambdaFn_one, Real.one_rpow, mul_one] at h_const
  have hy_pow : 0 < y ^ ν := Real.rpow_pos_of_pos hy0 ν
  have hLy : 0 < lambdaFn ν L y := h.lambdaFn_pos hy0 hy1
  have hden : ν + a 0 * (1 - y ^ ν) ≠ 0 := by
    have : y ^ ν ≤ 1 := Real.rpow_le_one hy0.le hy1 hν0.le
    nlinarith
  field_simp [hy_pow.ne', hLy.ne', ha0.ne', hden] at h_const ⊢
  linarith

/-- Remark: under Basic assumptions and `(1.12)` ($\delta = \Lambda$),
$\varrho(x) = \mathcal{O}(\mathcal{L}(x)/x^\nu)$ as $x \to \infty$. -/
theorem HasRemainderRepresentation.svRemainder_isBigO_of_delta_eq {a : ℕ → ℝ} {ν : ℝ}
    {L δ : ℝ → ℝ} (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) {lam : ℝ} (hlam : 0 < lam) :
    svRemainder L lam =O[atTop] fun x : ℝ ↦ L x / x ^ ν := by
  have h_eq : (fun x : ℝ ↦ L x / x ^ ν) =ᶠ[atTop] fun x : ℝ ↦ δ (1 / x) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    rw [hδ (1 / x) ⟨one_div_pos.mpr hx0, (div_le_one hx0).mpr hx⟩, lambdaFn_def, one_div_one_div,
      Real.div_rpow zero_le_one hx0.le, Real.one_rpow, one_div_mul_eq_div]
  refine (h.svRemainder_isBigO_delta hlam (C := max 1 ((1 + a 0 / ν) * lam ^ (-ν)))
    (le_max_of_le_left zero_le_one) ?_).congr' EventuallyEq.rfl h_eq.symm
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 / lam)] with x hx1 hxlam
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hlamx1 : 1 ≤ lam * x := by
    have := (div_le_iff₀' hlam).mp hxlam
    linarith
  intro t ht
  have ht1 : 1 ≤ t := (le_min hx1 hlamx1).trans ht.1
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hδt : |δ (1 / t)| = lambdaFn ν L (1 / t) := by
    rw [hδ (1 / t) ⟨one_div_pos.mpr ht0, (div_le_one ht0).mpr ht1⟩]
    exact abs_of_pos (h.lambdaFn_pos (one_div_pos.mpr ht0) ((div_le_one ht0).mpr ht1))
  have hδx : |δ (1 / x)| = lambdaFn ν L (1 / x) := by
    rw [hδ (1 / x) ⟨one_div_pos.mpr hx0, (div_le_one hx0).mpr hx1⟩]
    exact abs_of_pos (h.lambdaFn_pos (one_div_pos.mpr hx0) ((div_le_one hx0).mpr hx1))
  rw [hδt, hδx, h.lambdaFn_eq_of_delta_eq hδ (one_div_pos.mpr ht0) ((div_le_one ht0).mpr ht1),
    h.lambdaFn_eq_of_delta_eq hδ (one_div_pos.mpr hx0) ((div_le_one hx0).mpr hx1)]
  have ha0 : 0 < a 0 := h.a_zero_pos
  have hν0 : 0 < ν := h.nu_pos
  have hden_x : 0 < ν + a 0 * (1 - (1 / x) ^ ν) := by
    have : (1 / x) ^ ν ≤ 1 :=
      Real.rpow_le_one (one_div_nonneg.mpr hx0.le) ((div_le_one hx0).mpr hx1) hν0.le
    nlinarith
  have hden_t : 0 < ν + a 0 * (1 - (1 / t) ^ ν) := by
    have : (1 / t) ^ ν ≤ 1 :=
      Real.rpow_le_one (one_div_nonneg.mpr ht0.le) ((div_le_one ht0).mpr ht1) hν0.le
    nlinarith
  rcases le_or_gt 1 lam with hlam1 | hlam1
  · have hxt : x ≤ t := (uIcc_of_le (le_mul_of_one_le_left hx0.le hlam1) ▸ ht).1
    have hpow_le : (1 / t) ^ ν ≤ (1 / x) ^ ν :=
      Real.rpow_le_rpow (one_div_nonneg.mpr ht0.le) (one_div_le_one_div_of_le hx0 hxt) hν0.le
    have hden_le : ν + a 0 * (1 - (1 / x) ^ ν) ≤ ν + a 0 * (1 - (1 / t) ^ ν) := by nlinarith
    calc ν * a 0 * (1 / t) ^ ν / (ν + a 0 * (1 - (1 / t) ^ ν))
        ≤ ν * a 0 * (1 / x) ^ ν / (ν + a 0 * (1 - (1 / x) ^ ν)) :=
          div_le_div₀ (by positivity) (by gcongr) hden_x hden_le
      _ ≤ max 1 ((1 + a 0 / ν) * lam ^ (-ν)) *
            (ν * a 0 * (1 / x) ^ ν / (ν + a 0 * (1 - (1 / x) ^ ν))) :=
          le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · have hlamxt : lam * x ≤ t := (uIcc_of_ge (mul_le_of_le_one_left hx0.le hlam1.le) ▸ ht).1
    have hpow_le : (1 / t) ^ ν ≤ lam ^ (-ν) * (1 / x) ^ ν := by
      have h1 : 1 / t ≤ lam⁻¹ * (1 / x) := by
        rw [one_div, one_div, ← mul_inv]
        exact inv_anti₀ (mul_pos hlam hx0) hlamxt
      calc (1 / t) ^ ν ≤ (lam⁻¹ * (1 / x)) ^ ν :=
            Real.rpow_le_rpow (one_div_nonneg.mpr ht0.le) h1 hν0.le
        _ = lam ^ (-ν) * (1 / x) ^ ν := by
            rw [Real.mul_rpow (inv_nonneg.mpr hlam.le) (one_div_nonneg.mpr hx0.le),
              Real.inv_rpow hlam.le, Real.rpow_neg hlam.le]
    have hden_t_ge : ν ≤ ν + a 0 * (1 - (1 / t) ^ ν) := by
      have : (1 / t) ^ ν ≤ 1 :=
        Real.rpow_le_one (one_div_nonneg.mpr ht0.le) ((div_le_one ht0).mpr ht1) hν0.le
      nlinarith
    have hden_x_le : ν + a 0 * (1 - (1 / x) ^ ν) ≤ ν * (1 + a 0 / ν) := by
      have : 0 ≤ (1 / x) ^ ν := Real.rpow_nonneg (one_div_nonneg.mpr hx0.le) ν
      have hdiv : ν * (1 + a 0 / ν) = ν + a 0 := by field_simp [hν0.ne']
      nlinarith
    calc ν * a 0 * (1 / t) ^ ν / (ν + a 0 * (1 - (1 / t) ^ ν))
        ≤ ν * a 0 * (lam ^ (-ν) * (1 / x) ^ ν) / ν :=
          div_le_div₀ (by positivity) (by gcongr) hν0 hden_t_ge
      _ ≤ ((1 + a 0 / ν) * lam ^ (-ν)) *
            (ν * a 0 * (1 / x) ^ ν / (ν + a 0 * (1 - (1 / x) ^ ν))) := by
          have h1 : ν * a 0 * (lam ^ (-ν) * (1 / x) ^ ν) / ν =
              lam ^ (-ν) * (ν * a 0 * (1 / x) ^ ν) / ν := by ring
          rw [h1]
          have hmul : lam ^ (-ν) * (ν * a 0 * (1 / x) ^ ν) / ν *
              (ν + a 0 * (1 - (1 / x) ^ ν)) ≤
              (lam ^ (-ν) * (ν * a 0 * (1 / x) ^ ν) / ν) * (ν * (1 + a 0 / ν)) :=
            mul_le_mul_of_nonneg_left hden_x_le (by positivity)
          have hcancel : (lam ^ (-ν) * (ν * a 0 * (1 / x) ^ ν) / ν) * (ν * (1 + a 0 / ν)) =
              ((1 + a 0 / ν) * lam ^ (-ν)) * (ν * a 0 * (1 / x) ^ ν) := by
            field_simp [hν0.ne']
          rw [hcancel] at hmul
          calc lam ^ (-ν) * (ν * a 0 * (1 / x) ^ ν) / ν
              = (lam ^ (-ν) * (ν * a 0 * (1 / x) ^ ν) / ν *
                  (ν + a 0 * (1 - (1 / x) ^ ν))) / (ν + a 0 * (1 - (1 / x) ^ ν)) := by
                  field_simp [hden_x.ne']
            _ ≤ (((1 + a 0 / ν) * lam ^ (-ν)) * (ν * a 0 * (1 / x) ^ ν)) /
                  (ν + a 0 * (1 - (1 / x) ^ ν)) :=
                  div_le_div_of_nonneg_right hmul hden_x.le
            _ = ((1 + a 0 / ν) * lam ^ (-ν)) *
                  (ν * a 0 * (1 / x) ^ ν / (ν + a 0 * (1 - (1 / x) ^ ν))) := by ring
      _ ≤ max 1 ((1 + a 0 / ν) * lam ^ (-ν)) *
            (ν * a 0 * (1 / x) ^ ν / (ν + a 0 * (1 - (1 / x) ^ ν))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end BasicProperties

end Papers.arxiv_2108_12180

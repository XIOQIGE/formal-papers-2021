module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Saeed Bajalan, Nastaran Bajalan, "Novel ANN method for solving ordinary and fractional
Black-Scholes equation", arXiv:2105.11240 (v1), https://arxiv.org/abs/2105.11240
(DOI: 10.1155/2021/5511396). Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Finance.BlackScholes.Extension
public import TauCeti.Probability.Finance.BlackScholes.GeometricBrownianMotion

import TauCeti.Probability.Finance.BlackScholes.Greeks
import TauCeti.Probability.Finance.BlackScholes.Uniqueness

/-!
# Problem Formulation: Ordinary and Fractional Black–Scholes Models

Formalizes the mathematical problem formulation of Section 2 of Bajalan and
Bajalan (`arXiv:2105.11240v1`):

1. **Geometric Brownian Motion (GBM) dynamics and risk-neutral valuation**: links the underlying
   asset process $dS = r S\,\mathrm{d}t + \sigma S\,\mathrm{d}w$ to
   `TauCeti.Probability.geometricBrownianMotion`, its lognormal terminal distribution, and the
   discounted risk-neutral call and put expectations.
2. **Ordinary backward Black–Scholes differential operator**: defines
   $L U(S, t) = -\partial_t U - \frac{\sigma^2}{2} S^2 \partial_{SS} U - r S \partial_S U + r U$
   (`blackScholesOperator`), proves that the Black–Scholes European call and put
   formulas solve $L U = 0$ on $(0, \infty) \times (-\infty, T)$, and proves uniqueness in the
   classical linear-growth class.
3. **Time-fractional Black–Scholes differential operator**: defines
   $L_\alpha U(S, t) = -{}^C D_{0^+}^\alpha U + \gamma_1 \partial_{SS} U + \gamma_2 \partial_S U +
   \gamma_3 U + f$ (`fractionalBlackScholesOperator`) via the left-sided Caputo
   fractional derivative and establishes its $\alpha \to 1^-$ integer-order limit bridge to
   `Papers.arxiv_2105_11240.blackScholesOperator`.
4. **Terminal and spatial boundary conditions**: formalizes the terminal payoff and spatial
   boundary conditions on $[a, b] \times [0, T]$ (`HasOptionBoundaryConditions`)
   and instantiates them on European call and put solutions.

## Main declarations

- `Papers.arxiv_2105_11240.gbmTerminalSpotLaw`, `Papers.arxiv_2105_11240.gbmCallExpectation`,
  `Papers.arxiv_2105_11240.gbmPutExpectation`: GBM terminal law and risk-neutral option pricing.
- `blackScholesOperator`, `blackScholesOperator_def`,
  `Papers.arxiv_2105_11240.blackScholesOperator_eq_neg_forward`,
  `Papers.arxiv_2105_11240.blackScholesOperator_callPrice_eq_zero`,
  `Papers.arxiv_2105_11240.blackScholesOperator_putPrice_eq_zero`,
  `Papers.arxiv_2105_11240.eq_callValue_of_blackScholesOperator_eq_zero`,
  `eq_putValue_of_blackScholesOperator_eq_zero`: ordinary backward Black–Scholes
  operator, exact solutions, and linear-growth uniqueness.
- `Papers.arxiv_2105_11240.fractionalBlackScholesOperator`,
  `Papers.arxiv_2105_11240.fractionalBlackScholesOperator_def`,
  `Papers.arxiv_2105_11240.tendsto_fractionalBlackScholesOperator_nhdsLT_one`: time-fractional
  Black–Scholes operator and $\alpha \to 1^-$ limit recovery.
- `Papers.arxiv_2105_11240.HasOptionBoundaryConditions`,
  `Papers.arxiv_2105_11240.hasOptionBoundaryConditions_iff`,
  `Papers.arxiv_2105_11240.callValue_hasOptionBoundaryConditions`,
  `putValue_hasOptionBoundaryConditions`: terminal and spatial boundary conditions.

## Source correspondence

- Compiled source `elsarticle-template.tex`, Section 2 (lines 119–191):
  - Eq. (1) (lines 122–125): `gbmTerminalSpotLaw`, `gbmCallExpectation`,
    `gbmPutExpectation`.
  - Eq. (2) (lines 127–130): `blackScholesOperator`,
    `blackScholesOperator_callPrice_eq_zero`, `blackScholesOperator_putPrice_eq_zero`,
    `eq_callValue_of_blackScholesOperator_eq_zero`,
    `eq_putValue_of_blackScholesOperator_eq_zero`.
  - Eq. (3) (lines 135–138): `fractionalBlackScholesOperator`,
    `tendsto_fractionalBlackScholesOperator_nhdsLT_one`.
  - Eq. (4) (lines 182–190): `HasOptionBoundaryConditions`,
    `callValue_hasOptionBoundaryConditions`, `putValue_hasOptionBoundaryConditions`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.BlackScholes TauCeti.Probability
open scoped NNReal Topology

namespace Papers.arxiv_2105_11240

/-! ### Geometric Brownian Motion and Risk-Neutral Valuation -/

section GeometricBrownianMotion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Under the risk-neutral measure, a geometric Brownian motion `S_t` obeying
$\mathrm{d}S = r S\,\mathrm{d}t + \sigma S\,\mathrm{d}w$ has the lognormal law of
`terminalSpot s r σ t Z` for $Z \sim \mathcal{N}(0, 1)$. -/
theorem gbmTerminalSpotLaw (hB : IsPreBrownianReal B P) (s r σ : ℝ) (t : ℝ≥0) :
    HasLaw (geometricBrownianMotion s r σ B t)
      ((gaussianReal 0 1).map (terminalSpot s r σ t)) P :=
  hB.hasLaw_geometricBrownianMotion_terminalSpot s r σ t

/-- For `s, σ, K > 0` and maturity `t > 0`, the discounted expected call payoff
$\mathrm{e}^{-rt} \mathbb{E}[(S_t - K)^+]$ under geometric Brownian motion equals `callPrice`. -/
theorem gbmCallExpectation (hB : IsPreBrownianReal B P) {s r σ K : ℝ} {t : ℝ≥0}
    (hs : 0 < s) (hσ : 0 < σ) (hK : 0 < K) (ht : 0 < t) :
    callPrice s r σ K t =
      Real.exp (-r * t) * ∫ ω, (geometricBrownianMotion s r σ B t ω - K)⁺ ∂P :=
  hB.callPrice_eq_integral_geometricBrownianMotion hs hσ hK ht

/-- For `s, σ, K > 0` and maturity `t > 0`, the discounted expected put payoff
$\mathrm{e}^{-rt} \mathbb{E}[(K - S_t)^+]$ under geometric Brownian motion equals `putPrice`. -/
theorem gbmPutExpectation (hB : IsPreBrownianReal B P) {s r σ K : ℝ} {t : ℝ≥0}
    (hs : 0 < s) (hσ : 0 < σ) (hK : 0 < K) (ht : 0 < t) :
    putPrice s r σ K t =
      Real.exp (-r * t) * ∫ ω, (K - geometricBrownianMotion s r σ B t ω)⁺ ∂P :=
  hB.putPrice_eq_integral_geometricBrownianMotion hs hσ hK ht

end GeometricBrownianMotion

/-! ### Ordinary Backward Black–Scholes Operator -/

section OrdinaryBlackScholes

/-- Ordinary backward Black–Scholes differential operator:
$L U(S, t) = -\frac{\partial U}{\partial t} -
\frac{\sigma^2}{2} S^2 \frac{\partial^2 U}{\partial S^2} -
r S \frac{\partial U}{\partial S} + r U$. -/
noncomputable def blackScholesOperator (σ r : ℝ) (U : ℝ → ℝ → ℝ) (S t : ℝ) : ℝ :=
  -deriv (fun τ ↦ U S τ) t - (σ ^ 2 / 2) * S ^ 2 * deriv (deriv (fun x ↦ U x t)) S -
    r * S * deriv (fun x ↦ U x t) S + r * U S t

/-- Definitional unfolding of `blackScholesOperator`. -/
theorem blackScholesOperator_def (σ r : ℝ) (U : ℝ → ℝ → ℝ) (S t : ℝ) :
    blackScholesOperator σ r U S t =
      -deriv (fun τ ↦ U S τ) t - (σ ^ 2 / 2) * S ^ 2 * deriv (deriv (fun x ↦ U x t)) S -
        r * S * deriv (fun x ↦ U x t) S + r * U S t := rfl

/-- `blackScholesOperator` is the negation of the forward-signed Black–Scholes operator
$\partial_t U + \frac{\sigma^2 S^2}{2} \partial_{SS} U + r (S \partial_S U - U)$. -/
theorem blackScholesOperator_eq_neg_forward (σ r : ℝ) (U : ℝ → ℝ → ℝ) (S t : ℝ) :
    blackScholesOperator σ r U S t =
      -(deriv (fun τ ↦ U S τ) t +
        σ ^ 2 * S ^ 2 / 2 * deriv (deriv (fun x ↦ U x t)) S +
        r * (S * deriv (fun x ↦ U x t) S - U S t)) := by
  rw [blackScholesOperator_def]
  ring

/-- The closed-form European call price $U(S, t) = C(S, T - t)$ solves
`blackScholesOperator σ r U S t = 0` for all $S > 0$ and $t < T$. -/
theorem blackScholesOperator_callPrice_eq_zero {S r σ K T t : ℝ}
    (hS : 0 < S) (hK : 0 < K) (_hσ : σ ≠ 0) (ht : t < T) :
    blackScholesOperator σ r (fun x τ ↦ callPrice x r σ K (T - τ)) S t = 0 := by
  rw [blackScholesOperator_eq_neg_forward, callPrice_pde hS hK ht, neg_zero]

/-- The closed-form European put price $U(S, t) = P(S, T - t)$ solves
`blackScholesOperator σ r U S t = 0` for all $S > 0$ and $t < T$. -/
theorem blackScholesOperator_putPrice_eq_zero {S r σ K T t : ℝ}
    (hS : 0 < S) (hK : 0 < K) (_hσ : σ ≠ 0) (ht : t < T) :
    blackScholesOperator σ r (fun x τ ↦ putPrice x r σ K (T - τ)) S t = 0 := by
  rw [blackScholesOperator_eq_neg_forward, putPrice_pde hS hK ht, neg_zero]

/-- Uniqueness for the ordinary backward Black–Scholes equation with European call payoff:
any classical solution of linear growth solving `blackScholesOperator σ r U S t = 0` on
$(0, \infty) \times (0, T)$ with terminal value $(S - K)^+$ coincides with
`callValue S r σ K (T - t)` on $(0, \infty) \times [0, T]$. -/
theorem eq_callValue_of_blackScholesOperator_eq_zero {U : ℝ → ℝ → ℝ} {r σ K T A : ℝ}
    (hσ : 0 < σ) (hK : 0 < K)
    (hU : ContinuousOn (Function.uncurry U) (Ioi 0 ×ˢ Icc 0 T))
    (hcd : ∀ ⦃S⦄, 0 < S → ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun x ↦ U x t) S)
    (hdiff : ∀ ⦃S⦄, 0 < S → ∀ ⦃t⦄, t ∈ Ioo 0 T → DifferentiableAt ℝ (fun τ ↦ U S τ) t)
    (hpde : ∀ ⦃S⦄, 0 < S → ∀ ⦃t⦄, t ∈ Ioo 0 T → blackScholesOperator σ r U S t = 0)
    (hgrowth : ∀ ⦃S⦄, 0 < S → ∀ ⦃t⦄, t ∈ Icc 0 T → |U S t| ≤ A * (1 + S))
    (hterminal : ∀ ⦃S⦄, 0 < S → U S T = (S - K)⁺) :
    ∀ ⦃S⦄, 0 < S → ∀ ⦃t⦄, t ∈ Icc 0 T → U S t = callValue S r σ K (T - t) := by
  refine eq_callValue_of_pde hσ hK hU hcd hdiff (fun S hS t ht ↦ ?_) hgrowth hterminal
  have h := hpde hS ht
  rw [blackScholesOperator_eq_neg_forward, neg_eq_zero] at h
  exact h

/-- Uniqueness for the ordinary backward Black–Scholes equation with European put payoff:
any classical solution of linear growth solving `blackScholesOperator σ r U S t = 0` on
$(0, \infty) \times (0, T)$ with terminal value $(K - S)^+$ coincides with
`putValue S r σ K (T - t)` on $(0, \infty) \times [0, T]$. -/
theorem eq_putValue_of_blackScholesOperator_eq_zero {U : ℝ → ℝ → ℝ} {r σ K T A : ℝ}
    (hσ : 0 < σ) (hK : 0 < K)
    (hU : ContinuousOn (Function.uncurry U) (Ioi 0 ×ˢ Icc 0 T))
    (hcd : ∀ ⦃S⦄, 0 < S → ∀ ⦃t⦄, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun x ↦ U x t) S)
    (hdiff : ∀ ⦃S⦄, 0 < S → ∀ ⦃t⦄, t ∈ Ioo 0 T → DifferentiableAt ℝ (fun τ ↦ U S τ) t)
    (hpde : ∀ ⦃S⦄, 0 < S → ∀ ⦃t⦄, t ∈ Ioo 0 T → blackScholesOperator σ r U S t = 0)
    (hgrowth : ∀ ⦃S⦄, 0 < S → ∀ ⦃t⦄, t ∈ Icc 0 T → |U S t| ≤ A * (1 + S))
    (hterminal : ∀ ⦃S⦄, 0 < S → U S T = (K - S)⁺) :
    ∀ ⦃S⦄, 0 < S → ∀ ⦃t⦄, t ∈ Icc 0 T → U S t = putValue S r σ K (T - t) := by
  refine eq_putValue_of_pde hσ hK hU hcd hdiff (fun S hS t ht ↦ ?_) hgrowth hterminal
  have h := hpde hS ht
  rw [blackScholesOperator_eq_neg_forward, neg_eq_zero] at h
  exact h

end OrdinaryBlackScholes

/-! ### Time-Fractional Black–Scholes Operator -/

section FractionalBlackScholes

/-- Time-fractional Black–Scholes differential operator with left-sided Caputo fractional time
derivative ${}^C D_{0^+}^\alpha U$:
$L_\alpha U(S, t) = -{}^C D_{0^+}^\alpha U(S, t) +
\gamma_1(S, t) \frac{\partial^2 U}{\partial S^2} +
\gamma_2(S, t) \frac{\partial U}{\partial S} + \gamma_3(S, t) U(S, t) + f(S, t)$. -/
noncomputable def fractionalBlackScholesOperator (α : ℝ)
    (γ₁ γ₂ γ₃ f U : ℝ → ℝ → ℝ) (S t : ℝ) : ℝ :=
  -caputoDeriv α 0 (fun τ ↦ U S τ) t +
    γ₁ S t * deriv (deriv (fun x ↦ U x t)) S +
    γ₂ S t * deriv (fun x ↦ U x t) S +
    γ₃ S t * U S t + f S t

/-- Definitional unfolding of `fractionalBlackScholesOperator`. -/
theorem fractionalBlackScholesOperator_def (α : ℝ)
    (γ₁ γ₂ γ₃ f U : ℝ → ℝ → ℝ) (S t : ℝ) :
    fractionalBlackScholesOperator α γ₁ γ₂ γ₃ f U S t =
      -caputoDeriv α 0 (fun τ ↦ U S τ) t +
        γ₁ S t * deriv (deriv (fun x ↦ U x t)) S +
        γ₂ S t * deriv (fun x ↦ U x t) S +
        γ₃ S t * U S t + f S t := rfl

/-- Integer-order recovery as $\alpha \to 1^-$: when $t > 0$ and
$\tau \mapsto \partial_\tau U(S, \tau)$ is continuous on $[0, t]$, the time-fractional
Black–Scholes operator converges as $\alpha \to 1^-$ to its first-order time-derivative
counterpart (and in particular to `blackScholesOperator σ r U S t` when
$(\gamma_1, \gamma_2, \gamma_3, f) = (-\frac{\sigma^2}{2} S^2, -r S, r, 0)$). -/
theorem tendsto_fractionalBlackScholesOperator_nhdsLT_one
    (γ₁ γ₂ γ₃ f U : ℝ → ℝ → ℝ) {S t : ℝ} (ht : 0 < t)
    (hU : ContinuousOn (deriv (fun τ ↦ U S τ)) (Icc 0 t)) :
    Tendsto (fun α ↦ fractionalBlackScholesOperator α γ₁ γ₂ γ₃ f U S t)
      (𝓝[<] (1 : ℝ))
      (𝓝 (-deriv (fun τ ↦ U S τ) t +
        γ₁ S t * deriv (deriv (fun x ↦ U x t)) S +
        γ₂ S t * deriv (fun x ↦ U x t) S +
        γ₃ S t * U S t + f S t)) := by
  simp_rw [fractionalBlackScholesOperator_def]
  have hcap : Tendsto (fun α ↦ caputoDeriv α 0 (fun τ ↦ U S τ) t) (𝓝[<] (1 : ℝ))
      (𝓝 (deriv (fun τ ↦ U S τ) t)) :=
    tendsto_caputoDeriv_nhdsLT_one ht hU
  exact (((hcap.neg.add tendsto_const_nhds).add tendsto_const_nhds).add
    tendsto_const_nhds).add tendsto_const_nhds

end FractionalBlackScholes

/-! ### Terminal and Spatial Boundary Conditions -/

section BoundaryConditions

/-- Terminal payoff and spatial boundary conditions on `[a, b] × [0, T]`:
$U(S, T) = g(S)$ for $S \in [a, b]$, $U(a, t) = M_a(t)$ for $t \in [0, T]$, and
$U(b, t) = M_b(t)$ for $t \in [0, T]$. -/
def HasOptionBoundaryConditions (U : ℝ → ℝ → ℝ) (g M_a M_b : ℝ → ℝ) (a b T : ℝ) : Prop :=
  (∀ S ∈ Icc a b, U S T = g S) ∧
    (∀ t ∈ Icc 0 T, U a t = M_a t) ∧
    (∀ t ∈ Icc 0 T, U b t = M_b t)

/-- Equivalence unfolding `HasOptionBoundaryConditions`. -/
@[simp, grind =]
theorem hasOptionBoundaryConditions_iff (U : ℝ → ℝ → ℝ) (g M_a M_b : ℝ → ℝ) (a b T : ℝ) :
    HasOptionBoundaryConditions U g M_a M_b a b T ↔
      (∀ S ∈ Icc a b, U S T = g S) ∧
        (∀ t ∈ Icc 0 T, U a t = M_a t) ∧
        (∀ t ∈ Icc 0 T, U b t = M_b t) :=
  Iff.rfl

/-- On `[0, b] × [0, T]`, the extended European call price `U(S, t) = callValue S r σ K (T - t)`
satisfies the terminal payoff $g(S) = (S - K)^+$, zero-spot condition $M_0(t) = 0$, and
right-endpoint trace $M_b(t) = \mathrm{callValue}(b, r, \sigma, K, T - t)$. -/
theorem callValue_hasOptionBoundaryConditions {r σ K b T : ℝ} (hK : 0 ≤ K) :
    HasOptionBoundaryConditions
      (fun S t ↦ callValue S r σ K (T - t))
      (fun S ↦ (S - K)⁺)
      (fun _ ↦ 0)
      (fun t ↦ callValue b r σ K (T - t))
      0 b T := by
  refine ⟨fun S _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ rfl⟩
  · simp only [sub_self, callValue_maturity_zero]
  · simp only [callValue_spot_zero hK]

/-- On `[0, b] × [0, T]`, the extended European put price `U(S, t) = putValue S r σ K (T - t)`
satisfies the terminal payoff $g(S) = (K - S)^+$, zero-spot condition
$M_0(t) = K \mathrm{e}^{-r(T - t)}$, and right-endpoint trace
$M_b(t) = \mathrm{putValue}(b, r, \sigma, K, T - t)$. -/
theorem putValue_hasOptionBoundaryConditions {r σ K b T : ℝ} (hK : 0 ≤ K) :
    HasOptionBoundaryConditions
      (fun S t ↦ putValue S r σ K (T - t))
      (fun S ↦ (K - S)⁺)
      (fun t ↦ K * Real.exp (-r * (T - t)))
      (fun t ↦ putValue b r σ K (T - t))
      0 b T := by
  refine ⟨fun S _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ rfl⟩
  · simp only [sub_self, putValue_maturity_zero]
  · simp only [putValue_spot_zero hK]

end BoundaryConditions

end Papers.arxiv_2105_11240

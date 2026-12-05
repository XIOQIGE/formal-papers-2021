module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Tadano, Yoshihiko Susuki, Atsushi
   Ishigame, "Asymptotic Assessment of Distribution Voltage Profile Using a Nonlinear ODE
   Model", arXiv:2101.09945 (v1), https://arxiv.org/abs/2101.09945, DOI:
   https://doi.org/10.1587/nolta.13.149. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09945.PerturbationTheorems
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Formal Power-Series Audit and Repaired 3rd- and 4th-Order Perturbation IVPs

This module audits the formal regular perturbation derivation in Section 3.1
(`\eqref{eqn:per3}`, `\eqref{eqn:per4}`, lines 366–408) and Section 3.2 (`\eqref{eqn:v34}`,
lines 464–469) of Haruki Tadano, Yoshihiko Susuki, and Atsushi Ishigame, *Asymptotic Assessment
of Distribution Voltage Profile Using a Nonlinear ODE Model* (`arXiv:2101.09945v1`).

While Theorems 3.2 and 3.3 are true for the explicit linear ODEs stated in the paper, substituting
`\eqref{eqn:per}` into `\eqref{eqn:ode}` and matching powers of $\varepsilon$ up to
$\varepsilon^4$ reveals:
1. In `\eqref{eqn:per3}`, the $\varepsilon^3$ coefficient of $v^2 \theta' + s = 0$ gives
   $\theta_3' = -4 v_1^2 s_1 + (2 v_2 + v_1^2) s_1 = (2 v_2 - 3 v_1^2) s_1$ (opposite sign on
   $4 v_1^2 s_1$, propagating into `\eqref{eqn:per4}`).
2. In `\eqref{eqn:per3}`, `\eqref{eqn:per4}`, and `\eqref{eqn:v34}`, expanding
   $v^3 w' - s^2 + \varepsilon P_w v^2 = 0$ yields additional nonlinear products
   $-P_w v_1^2$ at order $\varepsilon^3$ and $6 s_1^2 v_1^2 + P_w(-2 v_1 v_2 + v_1^3)$ at order
   $\varepsilon^4$.

## Main declarations

- `Papers.arxiv_2101_09945.phase_ode_formal_expansion`,
  `Papers.arxiv_2101_09945.gradient_ode_formal_expansion`: exact $\varepsilon^1$–$\varepsilon^4$
  polynomial expansion identities for $v^2 \theta' + s = 0$ and
  $v^3 w' - s^2 + \varepsilon P_w v^2 = 0$.
- `Papers.arxiv_2101_09945.IsExactOrder3PerturbationSolution`,
  `Papers.arxiv_2101_09945.IsExactOrder4PerturbationSolution`,
  `Papers.arxiv_2101_09945.exactPertTheta3`..`exactPertV4`: repaired 3rd- and 4th-order regular
  perturbation predicates and explicit integral solutions.
- `Papers.arxiv_2101_09945.erratum_per3_rhs_mismatch`,
  `Papers.arxiv_2101_09945.erratum_per4_rhs_mismatch`: concrete counterexamples on a
  constant-load feeder showing `\eqref{eqn:per3}`, `\eqref{eqn:per4}`, and `\eqref{eqn:v34}`
  ($n = 3, 4$) differ from the exact $\varepsilon^3$ and $\varepsilon^4$ coefficients of
  `\eqref{eqn:ode}`.
- `Papers.arxiv_2101_09945.existsUnique_exactOrder3PerturbationSolution`,
  `Papers.arxiv_2101_09945.existsUnique_exactOrder4PerturbationSolution`: existence, $C^1([0, L])$
  regularity, and uniqueness for the repaired 3rd- and 4th-order IVPs.

## Source correspondence

Corresponds to `main.tex`, Section 3.1 (`\eqref{eqn:per3}`,
`\eqref{eqn:per4}`, lines 366–408) and Section 3.2 (`\eqref{eqn:v34}`, lines 464–469).

## Formalization notes

Documents and repairs item 1 in `Papers/arxiv_2101_09945/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2101_09945

/-- Exact formal power-series identity for the phase ODE $v^2 \theta' + s = 0$ with
$s = \varepsilon s_1$ up to order $\varepsilon^4$: vanishing of the $\varepsilon^1$–$\varepsilon^4$
coefficients requires $d\theta_1 = -s_1$, $d\theta_2 = 2 v_1 s_1$,
$d\theta_3 = (2 v_2 - 3 v_1^2) s_1$, and $d\theta_4 = (2 v_3 - 6 v_1 v_2 + 4 v_1^3) s_1$. -/
theorem phase_ode_formal_expansion (ε s1 v1 v2 v3 dθ1 dθ2 dθ3 dθ4 : ℝ)
    (h1 : dθ1 = -s1) (h2 : dθ2 = 2 * v1 * s1)
    (h3 : dθ3 = (2 * v2 - 3 * v1 ^ 2) * s1)
    (h4 : dθ4 = (2 * v3 - 6 * v1 * v2 + 4 * v1 ^ 3) * s1) :
    (1 + ε * v1 + ε ^ 2 * v2 + ε ^ 3 * v3) ^ 2 *
        (ε * dθ1 + ε ^ 2 * dθ2 + ε ^ 3 * dθ3 + ε ^ 4 * dθ4) + ε * s1 =
      ε ^ 5 * ((v2 ^ 2 + 2 * v1 * v3) * dθ1 + (2 * v3 + 2 * v1 * v2) * dθ2 +
          (2 * v2 + v1 ^ 2) * dθ3 + 2 * v1 * dθ4) +
        ε ^ 6 * (2 * v2 * v3 * dθ1 + (v2 ^ 2 + 2 * v1 * v3) * dθ2 +
          (2 * v3 + 2 * v1 * v2) * dθ3 + (2 * v2 + v1 ^ 2) * dθ4) +
        ε ^ 7 * (v3 ^ 2 * dθ1 + 2 * v2 * v3 * dθ2 + (v2 ^ 2 + 2 * v1 * v3) * dθ3 +
          (2 * v3 + 2 * v1 * v2) * dθ4) +
        ε ^ 8 * (v3 ^ 2 * dθ2 + 2 * v2 * v3 * dθ3 + (v2 ^ 2 + 2 * v1 * v3) * dθ4) +
        ε ^ 9 * (v3 ^ 2 * dθ3 + 2 * v2 * v3 * dθ4) +
        ε ^ 10 * (v3 ^ 2 * dθ4) := by
  subst h1 h2 h3 h4
  ring

/-- Exact formal power-series identity for the voltage-gradient ODE
$v^3 w' - s^2 + \varepsilon P_w v^2 = 0$ with $s = \varepsilon s_1$ up to order $\varepsilon^4$:
vanishing of the $\varepsilon^1$–$\varepsilon^4$ coefficients requires $dw_1 = -P_w$,
$dw_2 = s_1^2 + P_w v_1$, $dw_3 = -3 s_1^2 v_1 + P_w (v_2 - v_1^2)$, and
$dw_4 = s_1^2 (-3 v_2 + 6 v_1^2) + P_w (v_3 - 2 v_1 v_2 + v_1^3)$. -/
theorem gradient_ode_formal_expansion (ε s1 Pw v1 v2 v3 dw1 dw2 dw3 dw4 : ℝ)
    (h1 : dw1 = -Pw)
    (h2 : dw2 = s1 ^ 2 + Pw * v1)
    (h3 : dw3 = -3 * s1 ^ 2 * v1 + Pw * (v2 - v1 ^ 2))
    (h4 : dw4 = s1 ^ 2 * (-3 * v2 + 6 * v1 ^ 2) + Pw * (v3 - 2 * v1 * v2 + v1 ^ 3)) :
    (1 + ε * v1 + ε ^ 2 * v2 + ε ^ 3 * v3) ^ 3 *
        (ε * dw1 + ε ^ 2 * dw2 + ε ^ 3 * dw3 + ε ^ 4 * dw4) - (ε * s1) ^ 2 +
      ε * Pw * (1 + ε * v1 + ε ^ 2 * v2 + ε ^ 3 * v3) ^ 2 =
      ε ^ 5 * (Pw * (v2 ^ 2 + 2 * v1 * v3) +
          (3 * v2 ^ 2 + 6 * v1 * v3 + 3 * v1 ^ 2 * v2) * dw1 +
          (3 * v3 + 6 * v1 * v2 + v1 ^ 3) * dw2 +
          (3 * v2 + 3 * v1 ^ 2) * dw3 + 3 * v1 * dw4) +
        ε ^ 6 * (Pw * (2 * v2 * v3) +
          (6 * v2 * v3 + 3 * v1 * v2 ^ 2 + 3 * v1 ^ 2 * v3) * dw1 +
          (3 * v2 ^ 2 + 6 * v1 * v3 + 3 * v1 ^ 2 * v2) * dw2 +
          (3 * v3 + 6 * v1 * v2 + v1 ^ 3) * dw3 + (3 * v2 + 3 * v1 ^ 2) * dw4) +
        ε ^ 7 * (Pw * v3 ^ 2 +
          (3 * v3 ^ 2 + 6 * v1 * v2 * v3 + v2 ^ 3) * dw1 +
          (6 * v2 * v3 + 3 * v1 * v2 ^ 2 + 3 * v1 ^ 2 * v3) * dw2 +
          (3 * v2 ^ 2 + 6 * v1 * v3 + 3 * v1 ^ 2 * v2) * dw3 +
          (3 * v3 + 6 * v1 * v2 + v1 ^ 3) * dw4) +
        ε ^ 8 * ((3 * v2 ^ 2 * v3 + 3 * v1 * v3 ^ 2) * dw1 +
          (3 * v3 ^ 2 + 6 * v1 * v2 * v3 + v2 ^ 3) * dw2 +
          (6 * v2 * v3 + 3 * v1 * v2 ^ 2 + 3 * v1 ^ 2 * v3) * dw3 +
          (3 * v2 ^ 2 + 6 * v1 * v3 + 3 * v1 ^ 2 * v2) * dw4) +
        ε ^ 9 * ((3 * v2 * v3 ^ 2) * dw1 + (3 * v2 ^ 2 * v3 + 3 * v1 * v3 ^ 2) * dw2 +
          (3 * v3 ^ 2 + 6 * v1 * v2 * v3 + v2 ^ 3) * dw3 +
          (6 * v2 * v3 + 3 * v1 * v2 ^ 2 + 3 * v1 ^ 2 * v3) * dw4) +
        ε ^ 10 * (v3 ^ 3 * dw1 + (3 * v2 * v3 ^ 2) * dw2 +
          (3 * v2 ^ 2 * v3 + 3 * v1 * v3 ^ 2) * dw3 +
          (3 * v3 ^ 2 + 6 * v1 * v2 * v3 + v2 ^ 3) * dw4) +
        ε ^ 11 * (v3 ^ 3 * dw2 + (3 * v2 * v3 ^ 2) * dw3 +
          (3 * v2 ^ 2 * v3 + 3 * v1 * v3 ^ 2) * dw4) +
        ε ^ 12 * (v3 ^ 3 * dw3 + (3 * v2 * v3 ^ 2) * dw4) +
        ε ^ 13 * (v3 ^ 3 * dw4) := by
  subst h1 h2 h3 h4
  ring

/-- Repaired exact 3rd-order linear perturbation ODE predicate matching the $\varepsilon^3$
coefficient of `\eqref{eqn:ode}`. -/
def IsExactOrder3PerturbationSolution (L G B : ℝ)
    (pTilde qTilde v1 s1 v2 θ3 v3 s3 w3 : ℝ → ℝ) : Prop :=
  G ^ 2 + B ^ 2 ≠ 0 ∧
  ContDiffOn ℝ 1 θ3 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 v3 (Set.Icc 0 L) ∧
  ContDiffOn ℝ 1 s3 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 w3 (Set.Icc 0 L) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin θ3 (Set.Icc 0 L) x =
    (2 * v2 x - 3 * (v1 x) ^ 2) * s1 x) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin v3 (Set.Icc 0 L) x = w3 x) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin s3 (Set.Icc 0 L) x = 0) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin w3 (Set.Icc 0 L) x =
    - 3 * (s1 x) ^ 2 * v1 x +
      ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) * (v2 x - (v1 x) ^ 2)) ∧
  HasPerturbationBoundary L θ3 v3 s3 w3

theorem isExactOrder3PerturbationSolution_def (L G B : ℝ)
    (pTilde qTilde v1 s1 v2 θ3 v3 s3 w3 : ℝ → ℝ) :
    IsExactOrder3PerturbationSolution L G B pTilde qTilde v1 s1 v2 θ3 v3 s3 w3 =
      (G ^ 2 + B ^ 2 ≠ 0 ∧
      ContDiffOn ℝ 1 θ3 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 v3 (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 s3 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 w3 (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin θ3 (Set.Icc 0 L) x =
        (2 * v2 x - 3 * (v1 x) ^ 2) * s1 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin v3 (Set.Icc 0 L) x = w3 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin s3 (Set.Icc 0 L) x = 0) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin w3 (Set.Icc 0 L) x =
        - 3 * (s1 x) ^ 2 * v1 x +
          ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) * (v2 x - (v1 x) ^ 2)) ∧
      HasPerturbationBoundary L θ3 v3 s3 w3) := by rfl

@[simp, grind =]
theorem isExactOrder3PerturbationSolution_iff (L G B : ℝ)
    (pTilde qTilde v1 s1 v2 θ3 v3 s3 w3 : ℝ → ℝ) :
    IsExactOrder3PerturbationSolution L G B pTilde qTilde v1 s1 v2 θ3 v3 s3 w3 ↔
      G ^ 2 + B ^ 2 ≠ 0 ∧
      ContDiffOn ℝ 1 θ3 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 v3 (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 s3 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 w3 (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin θ3 (Set.Icc 0 L) x =
        (2 * v2 x - 3 * (v1 x) ^ 2) * s1 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin v3 (Set.Icc 0 L) x = w3 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin s3 (Set.Icc 0 L) x = 0) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin w3 (Set.Icc 0 L) x =
        - 3 * (s1 x) ^ 2 * v1 x +
          ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) * (v2 x - (v1 x) ^ 2)) ∧
      HasPerturbationBoundary L θ3 v3 s3 w3 := by rfl

/-- Repaired exact 4th-order linear perturbation ODE predicate matching the $\varepsilon^4$
coefficient of `\eqref{eqn:ode}`. -/
def IsExactOrder4PerturbationSolution (L G B : ℝ)
    (pTilde qTilde v1 s1 v2 v3 θ4 v4 s4 w4 : ℝ → ℝ) : Prop :=
  G ^ 2 + B ^ 2 ≠ 0 ∧
  ContDiffOn ℝ 1 θ4 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 v4 (Set.Icc 0 L) ∧
  ContDiffOn ℝ 1 s4 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 w4 (Set.Icc 0 L) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin θ4 (Set.Icc 0 L) x =
    (2 * v3 x - 6 * v1 x * v2 x + 4 * (v1 x) ^ 3) * s1 x) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin v4 (Set.Icc 0 L) x = w4 x) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin s4 (Set.Icc 0 L) x = 0) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin w4 (Set.Icc 0 L) x =
    (s1 x) ^ 2 * (- 3 * v2 x + 6 * (v1 x) ^ 2) +
      ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) *
        (v3 x - 2 * v1 x * v2 x + (v1 x) ^ 3)) ∧
  HasPerturbationBoundary L θ4 v4 s4 w4

theorem isExactOrder4PerturbationSolution_def (L G B : ℝ)
    (pTilde qTilde v1 s1 v2 v3 θ4 v4 s4 w4 : ℝ → ℝ) :
    IsExactOrder4PerturbationSolution L G B pTilde qTilde v1 s1 v2 v3 θ4 v4 s4 w4 =
      (G ^ 2 + B ^ 2 ≠ 0 ∧
      ContDiffOn ℝ 1 θ4 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 v4 (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 s4 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 w4 (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin θ4 (Set.Icc 0 L) x =
        (2 * v3 x - 6 * v1 x * v2 x + 4 * (v1 x) ^ 3) * s1 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin v4 (Set.Icc 0 L) x = w4 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin s4 (Set.Icc 0 L) x = 0) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin w4 (Set.Icc 0 L) x =
        (s1 x) ^ 2 * (- 3 * v2 x + 6 * (v1 x) ^ 2) +
          ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) *
            (v3 x - 2 * v1 x * v2 x + (v1 x) ^ 3)) ∧
      HasPerturbationBoundary L θ4 v4 s4 w4) := by rfl

@[simp, grind =]
theorem isExactOrder4PerturbationSolution_iff (L G B : ℝ)
    (pTilde qTilde v1 s1 v2 v3 θ4 v4 s4 w4 : ℝ → ℝ) :
    IsExactOrder4PerturbationSolution L G B pTilde qTilde v1 s1 v2 v3 θ4 v4 s4 w4 ↔
      G ^ 2 + B ^ 2 ≠ 0 ∧
      ContDiffOn ℝ 1 θ4 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 v4 (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 s4 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 w4 (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin θ4 (Set.Icc 0 L) x =
        (2 * v3 x - 6 * v1 x * v2 x + 4 * (v1 x) ^ 3) * s1 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin v4 (Set.Icc 0 L) x = w4 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin s4 (Set.Icc 0 L) x = 0) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin w4 (Set.Icc 0 L) x =
        (s1 x) ^ 2 * (- 3 * v2 x + 6 * (v1 x) ^ 2) +
          ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) *
            (v3 x - 2 * v1 x * v2 x + (v1 x) ^ 3)) ∧
      HasPerturbationBoundary L θ4 v4 s4 w4 := by rfl

/-- Canonical repaired 3rd-order voltage-gradient solution matching the exact $\varepsilon^3$
coefficient of `\eqref{eqn:ode}`. -/
noncomputable def exactPertW3 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in L..x, - 3 * (pertS1 L G B pTilde qTilde ξ) ^ 2 * pertV1 L G B pTilde qTilde ξ +
    ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) *
      (pertV2 L G B pTilde qTilde ξ - (pertV1 L G B pTilde qTilde ξ) ^ 2)

@[simp, grind =]
theorem exactPertW3_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    exactPertW3 L G B pTilde qTilde x =
      ∫ ξ in L..x, - 3 * (pertS1 L G B pTilde qTilde ξ) ^ 2 * pertV1 L G B pTilde qTilde ξ +
        ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) *
          (pertV2 L G B pTilde qTilde ξ - (pertV1 L G B pTilde qTilde ξ) ^ 2) := by rfl

/-- Canonical repaired 3rd-order voltage-phase solution matching the exact $\varepsilon^3$
coefficient of `\eqref{eqn:ode}`. -/
noncomputable def exactPertTheta3 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x,
    (2 * pertV2 L G B pTilde qTilde ξ - 3 * (pertV1 L G B pTilde qTilde ξ) ^ 2) *
      pertS1 L G B pTilde qTilde ξ

@[simp, grind =]
theorem exactPertTheta3_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    exactPertTheta3 L G B pTilde qTilde x =
      ∫ ξ in (0 : ℝ)..x,
        (2 * pertV2 L G B pTilde qTilde ξ - 3 * (pertV1 L G B pTilde qTilde ξ) ^ 2) *
          pertS1 L G B pTilde qTilde ξ := by rfl

/-- Canonical repaired 3rd-order voltage-amplitude solution matching the exact $\varepsilon^3$
coefficient of `\eqref{eqn:ode}`. -/
noncomputable def exactPertV3 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, exactPertW3 L G B pTilde qTilde ξ

@[simp, grind =]
theorem exactPertV3_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    exactPertV3 L G B pTilde qTilde x = ∫ ξ in (0 : ℝ)..x, exactPertW3 L G B pTilde qTilde ξ := by
  rfl

/-- Canonical repaired 4th-order voltage-gradient solution matching the exact $\varepsilon^4$
coefficient of `\eqref{eqn:ode}`. -/
noncomputable def exactPertW4 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in L..x,
    (pertS1 L G B pTilde qTilde ξ) ^ 2 *
        (- 3 * pertV2 L G B pTilde qTilde ξ + 6 * (pertV1 L G B pTilde qTilde ξ) ^ 2) +
      ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) *
        (exactPertV3 L G B pTilde qTilde ξ -
          2 * pertV1 L G B pTilde qTilde ξ * pertV2 L G B pTilde qTilde ξ +
          (pertV1 L G B pTilde qTilde ξ) ^ 3)

@[simp, grind =]
theorem exactPertW4_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    exactPertW4 L G B pTilde qTilde x =
      ∫ ξ in L..x,
        (pertS1 L G B pTilde qTilde ξ) ^ 2 *
            (- 3 * pertV2 L G B pTilde qTilde ξ + 6 * (pertV1 L G B pTilde qTilde ξ) ^ 2) +
          ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) *
            (exactPertV3 L G B pTilde qTilde ξ -
              2 * pertV1 L G B pTilde qTilde ξ * pertV2 L G B pTilde qTilde ξ +
              (pertV1 L G B pTilde qTilde ξ) ^ 3) := by rfl

/-- Canonical repaired 4th-order voltage-phase solution matching the exact $\varepsilon^4$
coefficient of `\eqref{eqn:ode}`. -/
noncomputable def exactPertTheta4 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x,
    (2 * exactPertV3 L G B pTilde qTilde ξ -
      6 * pertV1 L G B pTilde qTilde ξ * pertV2 L G B pTilde qTilde ξ +
      4 * (pertV1 L G B pTilde qTilde ξ) ^ 3) * pertS1 L G B pTilde qTilde ξ

@[simp, grind =]
theorem exactPertTheta4_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    exactPertTheta4 L G B pTilde qTilde x =
      ∫ ξ in (0 : ℝ)..x,
        (2 * exactPertV3 L G B pTilde qTilde ξ -
          6 * pertV1 L G B pTilde qTilde ξ * pertV2 L G B pTilde qTilde ξ +
          4 * (pertV1 L G B pTilde qTilde ξ) ^ 3) * pertS1 L G B pTilde qTilde ξ := by rfl

/-- Canonical repaired 4th-order voltage-amplitude solution matching the exact $\varepsilon^4$
coefficient of `\eqref{eqn:ode}`. -/
noncomputable def exactPertV4 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, exactPertW4 L G B pTilde qTilde ξ

@[simp, grind =]
theorem exactPertV4_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    exactPertV4 L G B pTilde qTilde x = ∫ ξ in (0 : ℝ)..x, exactPertW4 L G B pTilde qTilde ξ := by
  rfl

/-- Concrete erratum counterexample for Section 3.1 (`\eqref{eqn:per3}`, lines 369–380) and
Section 3.2 (`\eqref{eqn:v34}` at $n = 3$, line 467) of `arXiv:2101.09945v1`: on the valid
constant-load feeder $L = 1$, $G = 1$, $B = 1$ ($G^2 + B^2 = 2 > 0$), $\tilde{p} \equiv 1$,
$\tilde{q} \equiv 0$, at the midpoint $x = 1/2 \in [0, 1]$ where $s_1(1/2) = -1/4$ and
$v_1(1/2) = 3/16$, the paper's `\eqref{eqn:per3}` right-hand sides for $\theta_3'$ and $w_3'$
strictly disagree with the exact $\varepsilon^3$ coefficients of `\eqref{eqn:ode}`. -/
theorem erratum_per3_rhs_mismatch :
    let L : ℝ := 1
    let G : ℝ := 1
    let B : ℝ := 1
    let pTilde : ℝ → ℝ := fun _ ↦ 1
    let qTilde : ℝ → ℝ := fun _ ↦ 0
    let x : ℝ := 1 / 2
    0 < L ∧ G ^ 2 + B ^ 2 ≠ 0 ∧ ContinuousOn pTilde (Set.Icc 0 L) ∧
    ContinuousOn qTilde (Set.Icc 0 L) ∧ x ∈ Set.Icc 0 L ∧
    4 * (pertV1 L G B pTilde qTilde x) ^ 2 * pertS1 L G B pTilde qTilde x +
      (2 * pertV2 L G B pTilde qTilde x + (pertV1 L G B pTilde qTilde x) ^ 2) *
        pertS1 L G B pTilde qTilde x ≠
      (2 * pertV2 L G B pTilde qTilde x - 3 * (pertV1 L G B pTilde qTilde x) ^ 2) *
        pertS1 L G B pTilde qTilde x ∧
    - 3 * (pertS1 L G B pTilde qTilde x) ^ 2 * pertV1 L G B pTilde qTilde x +
      ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) * pertV2 L G B pTilde qTilde x ≠
      - 3 * (pertS1 L G B pTilde qTilde x) ^ 2 * pertV1 L G B pTilde qTilde x +
        ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) *
          (pertV2 L G B pTilde qTilde x - (pertV1 L G B pTilde qTilde x) ^ 2) := by
  intro L G B pTilde qTilde x
  have hs1 : pertS1 L G B pTilde qTilde x = - 1 / 4 := by
    simp only [pertS1_apply, L, G, B, pTilde, qTilde, x, intervalIntegral.integral_const,
      smul_eq_mul]
    norm_num
  have hw1 : ∀ ξ : ℝ, pertW1 L G B pTilde qTilde ξ = (1 - ξ) / 2 := by
    intro ξ
    simp only [pertW1_apply, L, G, B, pTilde, qTilde, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hv1 : pertV1 L G B pTilde qTilde x = 3 / 16 := by
    rw [pertV1_apply]
    have hcongr : (∫ ξ in (0 : ℝ)..x, pertW1 L G B pTilde qTilde ξ) =
        ∫ ξ in (0 : ℝ)..x, ((1 / 2 : ℝ) - (1 / 2 : ℝ) * ξ) := by
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      rw [hw1 ξ]
      ring
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) MeasureTheory.volume 0 x :=
      continuous_const.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun ξ : ℝ ↦ (1 / 2 : ℝ) * ξ) MeasureTheory.volume 0 x :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hid : (∫ ξ in (0 : ℝ)..x, ξ) = x ^ 2 / 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := 0) (b := x) (f := fun ξ : ℝ ↦ ξ * ξ / 2) (f' := fun ξ : ℝ ↦ ξ)
        (fun ξ _ ↦ by
          convert ((hasDerivAt_id' ξ).mul (hasDerivAt_id' ξ)).div_const 2 using 1
          ring)
        (continuous_id.intervalIntegrable 0 x)
      rw [h]
      ring
    rw [hcongr, intervalIntegral.integral_sub hint1 hint2]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hid]
    simp only [smul_eq_mul, x]
    norm_num
  refine ⟨by norm_num, by norm_num, continuousOn_const, continuousOn_const,
    ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [hs1, hv1]
    intro h
    linarith
  · rw [hs1, hv1]
    simp only [G, B, pTilde, qTilde]
    intro h
    linarith

theorem exactPertW3_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    exactPertW3 L G B pTilde qTilde = fun x ↦
      ∫ ξ in L..x, - 3 * (pertS1 L G B pTilde qTilde ξ) ^ 2 * pertV1 L G B pTilde qTilde ξ +
        ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) *
          (pertV2 L G B pTilde qTilde ξ - (pertV1 L G B pTilde qTilde ξ) ^ 2) := by rfl

private theorem contDiffOn_exactPertW3 {L : ℝ} (hL : 0 < L) (G B : ℝ)
    {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContDiffOn ℝ 1 (exactPertW3 L G B pTilde qTilde) (Set.Icc 0 L) := by
  have hs1 := (contDiffOn_pertS1 hL G B hp hq).continuousOn
  have hv1 := (contDiffOn_pertV1 hL G B hp hq).continuousOn
  have hv2 := (contDiffOn_pertV2 hL G B hp hq).continuousOn
  have hsrc : ContinuousOn
      (fun x ↦ (G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) (Set.Icc 0 L) :=
    ((continuousOn_const.mul hp).add (continuousOn_const.mul hq)).div_const (G ^ 2 + B ^ 2)
  rw [exactPertW3_def]
  refine contDiffOn_integral_right_of_continuousOn_Icc hL ?_
  exact ((continuousOn_const.mul (hs1.pow 2)).mul hv1).add (hsrc.mul (hv2.sub (hv1.pow 2)))

/-- Concrete erratum counterexample for Section 3.1 (`\eqref{eqn:per4}`, lines 386–407) and
Section 3.2 (`\eqref{eqn:v34}` at $n = 4$, line 467) of `arXiv:2101.09945v1`: on the same valid
constant-load feeder $L = 1$, $G = 1$, $B = 1$ ($G^2 + B^2 = 2 \neq 0$), $\tilde{p} \equiv 1$,
$\tilde{q} \equiv 0$, at $x = 1/2 \in [0, 1]$, the paper's `\eqref{eqn:per4}` right-hand sides for
both $\theta_4'$ (evaluated against `pertV3` or `exactPertV3`) and $w_4'$ strictly disagree with
the exact $\varepsilon^4$ coefficients of `\eqref{eqn:ode}`. -/
theorem erratum_per4_rhs_mismatch :
    let L : ℝ := 1
    let G : ℝ := 1
    let B : ℝ := 1
    let pTilde : ℝ → ℝ := fun _ ↦ 1
    let qTilde : ℝ → ℝ := fun _ ↦ 0
    let x : ℝ := 1 / 2
    0 < L ∧ G ^ 2 + B ^ 2 ≠ 0 ∧ ContinuousOn pTilde (Set.Icc 0 L) ∧
    ContinuousOn qTilde (Set.Icc 0 L) ∧ x ∈ Set.Icc 0 L ∧
    - 2 * pertV1 L G B pTilde qTilde x *
        (4 * (pertV1 L G B pTilde qTilde x) ^ 2 * pertS1 L G B pTilde qTilde x +
          (2 * pertV2 L G B pTilde qTilde x + (pertV1 L G B pTilde qTilde x) ^ 2) *
            pertS1 L G B pTilde qTilde x) -
      (2 * pertV2 L G B pTilde qTilde x + (pertV1 L G B pTilde qTilde x) ^ 2) *
        (2 * pertV1 L G B pTilde qTilde x * pertS1 L G B pTilde qTilde x) -
      2 * (pertV3 L G B pTilde qTilde x +
        pertV1 L G B pTilde qTilde x * pertV2 L G B pTilde qTilde x) *
        (- pertS1 L G B pTilde qTilde x) ≠
      (2 * exactPertV3 L G B pTilde qTilde x -
        6 * pertV1 L G B pTilde qTilde x * pertV2 L G B pTilde qTilde x +
        4 * (pertV1 L G B pTilde qTilde x) ^ 3) * pertS1 L G B pTilde qTilde x ∧
    - 3 * (pertS1 L G B pTilde qTilde x) ^ 2 * pertV2 L G B pTilde qTilde x +
      ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) * pertV3 L G B pTilde qTilde x ≠
      (pertS1 L G B pTilde qTilde x) ^ 2 *
          (- 3 * pertV2 L G B pTilde qTilde x + 6 * (pertV1 L G B pTilde qTilde x) ^ 2) +
        ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) *
          (exactPertV3 L G B pTilde qTilde x -
            2 * pertV1 L G B pTilde qTilde x * pertV2 L G B pTilde qTilde x +
            (pertV1 L G B pTilde qTilde x) ^ 3) := by
  intro L G B pTilde qTilde x
  have hs1 : ∀ ξ : ℝ, pertS1 L G B pTilde qTilde ξ = (ξ - 1) / 2 := by
    intro ξ
    simp only [pertS1_apply, L, G, B, pTilde, qTilde, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hw1 : ∀ ξ : ℝ, pertW1 L G B pTilde qTilde ξ = (1 - ξ) / 2 := by
    intro ξ
    simp only [pertW1_apply, L, G, B, pTilde, qTilde, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hint_id : ∀ b : ℝ, (∫ ξ in (0 : ℝ)..b, ξ) = b ^ 2 / 2 := by
    intro b
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b)
      (f := fun ξ : ℝ ↦ ξ * ξ / 2) (f' := fun ξ : ℝ ↦ ξ)
      (fun ξ _ ↦ by
        convert ((hasDerivAt_id' ξ).mul (hasDerivAt_id' ξ)).div_const 2 using 1
        ring)
      (continuous_id.intervalIntegrable 0 b)
    rw [h]
    ring
  have hv1 : ∀ ξ : ℝ, pertV1 L G B pTilde qTilde ξ = ξ / 2 - ξ ^ 2 / 4 := by
    intro ξ
    rw [pertV1_apply]
    have hcongr : (∫ η in (0 : ℝ)..ξ, pertW1 L G B pTilde qTilde η) =
        ∫ η in (0 : ℝ)..ξ, ((1 / 2 : ℝ) - (1 / 2 : ℝ) * η) := by
      refine intervalIntegral.integral_congr fun η _ ↦ ?_
      rw [hw1 η]
      ring
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) MeasureTheory.volume 0 ξ :=
      continuous_const.intervalIntegrable 0 ξ
    have hint2 : IntervalIntegrable (fun η : ℝ ↦ (1 / 2 : ℝ) * η) MeasureTheory.volume 0 ξ :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 ξ
    rw [hcongr, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_id ξ]
    simp only [smul_eq_mul]
    ring
  have hv1_pos : ∀ ξ ∈ Set.Ioc (0 : ℝ) 1, 0 < pertV1 L G B pTilde qTilde ξ := by
    intro ξ hξ
    rw [hv1 ξ]
    have h1 : 0 < ξ := hξ.1
    have h2 : ξ ≤ 1 := hξ.2
    nlinarith
  have hv1_nonneg : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ pertV1 L G B pTilde qTilde ξ := by
    intro ξ hξ
    rw [hv1 ξ]
    have h1 : 0 ≤ ξ := hξ.1
    have h2 : ξ ≤ 1 := hξ.2
    nlinarith
  have hs1_cont : Continuous (pertS1 L G B pTilde qTilde) := by
    have h : Continuous (fun ξ : ℝ ↦ (ξ - 1) / 2) :=
      (continuous_id.sub continuous_const).div_const 2
    exact h.congr fun ξ ↦ (hs1 ξ).symm
  have hv1_cont : Continuous (pertV1 L G B pTilde qTilde) := by
    have h : Continuous (fun ξ : ℝ ↦ ξ / 2 - ξ ^ 2 / 4) :=
      (continuous_id.div_const 2).sub ((continuous_pow 2).div_const 4)
    exact h.congr fun ξ ↦ (hv1 ξ).symm
  have hsrc_eq : ∀ η : ℝ, (G * pTilde η + B * qTilde η) / (G ^ 2 + B ^ 2) = 1 / 2 := by
    intro η
    simp only [G, B, pTilde, qTilde]
    norm_num
  have hw2_neg : ∀ ξ ∈ Set.Ico (0 : ℝ) 1, pertW2 L G B pTilde qTilde ξ < 0 := by
    intro ξ hξ
    change pertW2 1 G B pTilde qTilde ξ < 0
    rw [pertW2_apply, intervalIntegral.integral_symm ξ 1, neg_lt_zero]
    have hcont : ContinuousOn (fun η ↦ (pertS1 1 G B pTilde qTilde η) ^ 2 +
        ((G * pTilde η + B * qTilde η) / (G ^ 2 + B ^ 2)) *
          pertV1 1 G B pTilde qTilde η) (Set.Icc ξ 1) :=
      ((hs1_cont.pow 2).add (continuous_const.mul hv1_cont)).continuousOn.congr
        fun η _ ↦ by rw [hsrc_eq η]; rfl
    refine intervalIntegral.integral_pos hξ.2 hcont (fun η hη ↦ ?_) ⟨1, ⟨hξ.2.le, le_rfl⟩, ?_⟩
    · have hη_mem : η ∈ Set.Icc (0 : ℝ) 1 := ⟨hξ.1.trans hη.1.le, hη.2⟩
      rw [hsrc_eq η]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hv1_nonneg η hη_mem))
    · rw [hsrc_eq 1, hs1 1, hv1 1]
      norm_num
  have hw2_contOn : ContinuousOn (pertW2 L G B pTilde qTilde) (Set.Icc 0 1) :=
    (contDiffOn_pertW2 (L := L) zero_lt_one G B continuousOn_const
      continuousOn_const).continuousOn
  have hv2_neg : ∀ ξ ∈ Set.Ioc (0 : ℝ) 1, pertV2 L G B pTilde qTilde ξ < 0 := by
    intro ξ hξ
    rw [pertV2_apply, ← neg_pos, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_pos hξ.1
      (hw2_contOn.neg.mono (Set.Icc_subset_Icc_right hξ.2)) (fun η hη ↦ ?_)
      ⟨ξ / 2, ⟨by linarith [hξ.1], by linarith [hξ.1]⟩, ?_⟩
    · by_cases hη1 : η = 1
      · subst hη1
        simp [L]
      · exact neg_nonneg.2 (hw2_neg η ⟨hη.1.le,
          lt_of_le_of_ne (hη.2.trans hξ.2) hη1⟩).le
    · have hhalf : ξ / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hξ.1], by linarith [hξ.1, hξ.2]⟩
      exact neg_pos.2 (hw2_neg (ξ / 2) hhalf)
  have hw3_diff_pos : ∀ ξ ∈ Set.Ico (0 : ℝ) 1,
      pertW3 L G B pTilde qTilde ξ < exactPertW3 L G B pTilde qTilde ξ := by
    intro ξ hξ
    change pertW3 1 G B pTilde qTilde ξ < exactPertW3 1 G B pTilde qTilde ξ
    rw [← sub_pos, exactPertW3_apply, pertW3_apply]
    have hdiff_int :
        (∫ η in (1 : ℝ)..ξ,
            - 3 * (pertS1 1 G B pTilde qTilde η) ^ 2 * pertV1 1 G B pTilde qTilde η +
              ((G * pTilde η + B * qTilde η) / (G ^ 2 + B ^ 2)) *
                (pertV2 1 G B pTilde qTilde η - (pertV1 1 G B pTilde qTilde η) ^ 2)) -
          (∫ η in (1 : ℝ)..ξ,
            - 3 * (pertS1 1 G B pTilde qTilde η) ^ 2 * pertV1 1 G B pTilde qTilde η +
              ((G * pTilde η + B * qTilde η) / (G ^ 2 + B ^ 2)) *
                pertV2 1 G B pTilde qTilde η) =
          ∫ η in ξ..(1 : ℝ), (1 / 2 : ℝ) * (pertV1 1 G B pTilde qTilde η) ^ 2 := by
      have hv2_contOn : ContinuousOn (pertV2 1 G B pTilde qTilde) (Set.Icc 0 1) :=
        (contDiffOn_pertV2 (L := 1) zero_lt_one G B continuousOn_const
          continuousOn_const).continuousOn
      have hsub_int : Set.uIcc (1 : ℝ) ξ ⊆ Set.Icc 0 1 :=
        Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ⟨hξ.1, hξ.2.le⟩
      have hsrc_c : ContinuousOn (fun η ↦ (G * pTilde η + B * qTilde η) / (G ^ 2 + B ^ 2))
          (Set.Icc 0 1) :=
        continuousOn_const.congr fun η _ ↦ hsrc_eq η
      have h1 : ContinuousOn (fun η ↦
          - 3 * (pertS1 1 G B pTilde qTilde η) ^ 2 * pertV1 1 G B pTilde qTilde η +
            ((G * pTilde η + B * qTilde η) / (G ^ 2 + B ^ 2)) *
              (pertV2 1 G B pTilde qTilde η - (pertV1 1 G B pTilde qTilde η) ^ 2))
          (Set.uIcc (1 : ℝ) ξ) :=
        (((continuousOn_const.mul (hs1_cont.continuousOn.pow 2)).mul
          hv1_cont.continuousOn).add
          (hsrc_c.mul (hv2_contOn.sub (hv1_cont.continuousOn.pow 2)))).mono hsub_int
      have h2 : ContinuousOn (fun η ↦
          - 3 * (pertS1 1 G B pTilde qTilde η) ^ 2 * pertV1 1 G B pTilde qTilde η +
            ((G * pTilde η + B * qTilde η) / (G ^ 2 + B ^ 2)) *
              pertV2 1 G B pTilde qTilde η) (Set.uIcc (1 : ℝ) ξ) :=
        (((continuousOn_const.mul (hs1_cont.continuousOn.pow 2)).mul
          hv1_cont.continuousOn).add (hsrc_c.mul hv2_contOn)).mono hsub_int
      rw [← intervalIntegral.integral_sub h1.intervalIntegrable h2.intervalIntegrable]
      rw [intervalIntegral.integral_symm ξ 1, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun η _ ↦ ?_
      rw [hsrc_eq η]
      ring
    rw [hdiff_int]
    refine intervalIntegral.integral_pos hξ.2
      ((continuous_const.mul (hv1_cont.pow 2)).continuousOn)
      (fun η _ ↦ mul_nonneg (by norm_num) (sq_nonneg _))
      ⟨(ξ + 1) / 2, ⟨by linarith [hξ.2], by linarith [hξ.2]⟩, ?_⟩
    have hmid : (ξ + 1) / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    exact mul_pos (by norm_num) (sq_pos_of_pos (hv1_pos ((ξ + 1) / 2) hmid))
  have hv3_lt : pertV3 L G B pTilde qTilde x < exactPertV3 L G B pTilde qTilde x := by
    rw [← sub_pos, exactPertV3_apply, pertV3_apply]
    have hw3c : ContinuousOn (pertW3 L G B pTilde qTilde) (Set.Icc 0 1) :=
      (contDiffOn_pertW3 (L := L) zero_lt_one G B continuousOn_const
        continuousOn_const).continuousOn
    have hew3c : ContinuousOn (exactPertW3 L G B pTilde qTilde) (Set.Icc 0 1) :=
      (contDiffOn_exactPertW3 (L := L) zero_lt_one G B continuousOn_const
        continuousOn_const).continuousOn
    have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.Icc 0 1 :=
      Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
    rw [← intervalIntegral.integral_sub (hew3c.mono hsub).intervalIntegrable
      (hw3c.mono hsub).intervalIntegrable]
    refine intervalIntegral.integral_pos (by norm_num)
      ((hew3c.sub hw3c).mono (Set.Icc_subset_Icc_right (by norm_num)))
      (fun η hη ↦ ?_) ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    · have hη_lt : η ∈ Set.Ico (0 : ℝ) 1 := ⟨hη.1.le, lt_of_le_of_lt hη.2 (by norm_num)⟩
      exact sub_nonneg.2 (hw3_diff_pos η hη_lt).le
    · exact sub_pos.2 (hw3_diff_pos (1 / 4) ⟨by norm_num, by norm_num⟩)
  have hs1x : pertS1 L G B pTilde qTilde x = - 1 / 4 := by
    rw [hs1 x]
    norm_num
  have hv1x : 0 < pertV1 L G B pTilde qTilde x := hv1_pos x ⟨by norm_num, by norm_num⟩
  have hv2x : pertV2 L G B pTilde qTilde x < 0 := hv2_neg x ⟨by norm_num, by norm_num⟩
  refine ⟨by norm_num, by norm_num, continuousOn_const, continuousOn_const,
    ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have hdiff_θ :
        (- 2 * pertV1 L G B pTilde qTilde x *
            (4 * (pertV1 L G B pTilde qTilde x) ^ 2 * pertS1 L G B pTilde qTilde x +
              (2 * pertV2 L G B pTilde qTilde x + (pertV1 L G B pTilde qTilde x) ^ 2) *
                pertS1 L G B pTilde qTilde x) -
          (2 * pertV2 L G B pTilde qTilde x + (pertV1 L G B pTilde qTilde x) ^ 2) *
            (2 * pertV1 L G B pTilde qTilde x * pertS1 L G B pTilde qTilde x) -
          2 * (pertV3 L G B pTilde qTilde x +
            pertV1 L G B pTilde qTilde x * pertV2 L G B pTilde qTilde x) *
            (- pertS1 L G B pTilde qTilde x)) -
        (2 * exactPertV3 L G B pTilde qTilde x -
          6 * pertV1 L G B pTilde qTilde x * pertV2 L G B pTilde qTilde x +
          4 * (pertV1 L G B pTilde qTilde x) ^ 3) * pertS1 L G B pTilde qTilde x =
        (2 * (exactPertV3 L G B pTilde qTilde x - pertV3 L G B pTilde qTilde x) +
          16 * (pertV1 L G B pTilde qTilde x) ^ 3) * (- pertS1 L G B pTilde qTilde x) := by
      ring
    have hneg_diff :
        (2 * (exactPertV3 L G B pTilde qTilde x - pertV3 L G B pTilde qTilde x) +
          16 * (pertV1 L G B pTilde qTilde x) ^ 3) * (- pertS1 L G B pTilde qTilde x) ≠ 0 := by
      have hpos1 : 0 < 2 * (exactPertV3 L G B pTilde qTilde x - pertV3 L G B pTilde qTilde x) +
          16 * (pertV1 L G B pTilde qTilde x) ^ 3 :=
        add_pos (mul_pos two_pos (sub_pos.2 hv3_lt)) (mul_pos (by norm_num) (pow_pos hv1x 3))
      have hpos2 : 0 < - pertS1 L G B pTilde qTilde x := by
        rw [hs1x]
        norm_num
      exact ne_of_gt (mul_pos hpos1 hpos2)
    intro heq
    apply hneg_diff
    rw [← hdiff_θ, heq, sub_self]
  · have hdiff_w :
        ((pertS1 L G B pTilde qTilde x) ^ 2 *
            (- 3 * pertV2 L G B pTilde qTilde x + 6 * (pertV1 L G B pTilde qTilde x) ^ 2) +
          ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) *
            (exactPertV3 L G B pTilde qTilde x -
              2 * pertV1 L G B pTilde qTilde x * pertV2 L G B pTilde qTilde x +
              (pertV1 L G B pTilde qTilde x) ^ 3)) -
        (- 3 * (pertS1 L G B pTilde qTilde x) ^ 2 * pertV2 L G B pTilde qTilde x +
          ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) * pertV3 L G B pTilde qTilde x) =
        6 * (pertS1 L G B pTilde qTilde x) ^ 2 * (pertV1 L G B pTilde qTilde x) ^ 2 +
          (1 / 2 : ℝ) *
            ((exactPertV3 L G B pTilde qTilde x - pertV3 L G B pTilde qTilde x) +
              (- 2 * pertV1 L G B pTilde qTilde x * pertV2 L G B pTilde qTilde x) +
              (pertV1 L G B pTilde qTilde x) ^ 3) := by
      rw [hsrc_eq x]
      ring
    have hpos_w :
        0 < 6 * (pertS1 L G B pTilde qTilde x) ^ 2 * (pertV1 L G B pTilde qTilde x) ^ 2 +
          (1 / 2 : ℝ) *
            ((exactPertV3 L G B pTilde qTilde x - pertV3 L G B pTilde qTilde x) +
              (- 2 * pertV1 L G B pTilde qTilde x * pertV2 L G B pTilde qTilde x) +
              (pertV1 L G B pTilde qTilde x) ^ 3) := by
      have hs1sq : 0 < (pertS1 L G B pTilde qTilde x) ^ 2 := by
        rw [hs1x]
        norm_num
      have ht1 : 0 < 6 * (pertS1 L G B pTilde qTilde x) ^ 2 * (pertV1 L G B pTilde qTilde x) ^ 2 :=
        mul_pos (mul_pos (by norm_num) hs1sq) (sq_pos_of_pos hv1x)
      have ht2 : 0 < - 2 * pertV1 L G B pTilde qTilde x * pertV2 L G B pTilde qTilde x := by
        nlinarith [hv1x, hv2x]
      have ht3 : 0 < (pertV1 L G B pTilde qTilde x) ^ 3 := pow_pos hv1x 3
      linarith [sub_pos.2 hv3_lt]
    intro heq
    have h0 :
        6 * (pertS1 L G B pTilde qTilde x) ^ 2 * (pertV1 L G B pTilde qTilde x) ^ 2 +
          (1 / 2 : ℝ) *
            ((exactPertV3 L G B pTilde qTilde x - pertV3 L G B pTilde qTilde x) +
              (- 2 * pertV1 L G B pTilde qTilde x * pertV2 L G B pTilde qTilde x) +
              (pertV1 L G B pTilde qTilde x) ^ 3) = 0 := by
      rw [← hdiff_w, heq, sub_self]
    linarith

/-- Existence, $C^1([0, L])$ regularity, and uniqueness for the repaired exact 3rd-order regular
perturbation IVP matching the $\varepsilon^3$ coefficient of `\eqref{eqn:ode}`. -/
theorem existsUnique_exactOrder3PerturbationSolution {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    IsExactOrder3PerturbationSolution L G B pTilde qTilde
      (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde) (pertV2 L G B pTilde qTilde)
      (exactPertTheta3 L G B pTilde qTilde) (exactPertV3 L G B pTilde qTilde)
      pertS3 (exactPertW3 L G B pTilde qTilde) ∧
    ∀ θ3 v3 s3 w3 : ℝ → ℝ, IsExactOrder3PerturbationSolution L G B pTilde qTilde
        (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde)
        (pertV2 L G B pTilde qTilde) θ3 v3 s3 w3 →
      Set.EqOn θ3 (exactPertTheta3 L G B pTilde qTilde) (Set.Icc 0 L) ∧
      Set.EqOn v3 (exactPertV3 L G B pTilde qTilde) (Set.Icc 0 L) ∧
      Set.EqOn s3 pertS3 (Set.Icc 0 L) ∧
      Set.EqOn w3 (exactPertW3 L G B pTilde qTilde) (Set.Icc 0 L) := by
  have hs1 := (contDiffOn_pertS1 hL G B hp hq).continuousOn
  have hv1 := (contDiffOn_pertV1 hL G B hp hq).continuousOn
  have hv2 := (contDiffOn_pertV2 hL G B hp hq).continuousOn
  have hsrc : ContinuousOn
      (fun x ↦ (G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) (Set.Icc 0 L) :=
    ((continuousOn_const.mul hp).add (continuousOn_const.mul hq)).div_const (G ^ 2 + B ^ 2)
  have hθ_int : ContinuousOn (fun ξ ↦
      (2 * pertV2 L G B pTilde qTilde ξ - 3 * (pertV1 L G B pTilde qTilde ξ) ^ 2) *
        pertS1 L G B pTilde qTilde ξ) (Set.Icc 0 L) :=
    ((continuousOn_const.mul hv2).sub (continuousOn_const.mul (hv1.pow 2))).mul hs1
  have hw_int : ContinuousOn (fun ξ ↦
      - 3 * (pertS1 L G B pTilde qTilde ξ) ^ 2 * pertV1 L G B pTilde qTilde ξ +
        ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) *
          (pertV2 L G B pTilde qTilde ξ - (pertV1 L G B pTilde qTilde ξ) ^ 2)) (Set.Icc 0 L) :=
    ((continuousOn_const.mul (hs1.pow 2)).mul hv1).add (hsrc.mul (hv2.sub (hv1.pow 2)))
  have hw3_cd := contDiffOn_integral_right_of_continuousOn_Icc hL hw_int
  have hv3_cd := contDiffOn_integral_zero_of_continuousOn_Icc hL hw3_cd.continuousOn
  have hθ3_cd := contDiffOn_integral_zero_of_continuousOn_Icc hL hθ_int
  have hex : IsExactOrder3PerturbationSolution L G B pTilde qTilde
      (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde) (pertV2 L G B pTilde qTilde)
      (exactPertTheta3 L G B pTilde qTilde) (exactPertV3 L G B pTilde qTilde)
      pertS3 (exactPertW3 L G B pTilde qTilde) := by
    refine ⟨hGB, hθ3_cd, hv3_cd, by rw [pertS3_def]; exact contDiffOn_const, hw3_cd,
      fun _ hx ↦ derivWithin_integral_zero_of_continuousOn_Icc hL hθ_int hx,
      fun _ hx ↦ derivWithin_integral_zero_of_continuousOn_Icc hL hw3_cd.continuousOn hx,
      ?_, fun _ hx ↦ derivWithin_integral_right_of_continuousOn_Icc hL hw_int hx, ?_⟩
    · intro x hx; rw [pertS3_def]
      exact (hasDerivWithinAt_const x (Set.Icc 0 L) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hL x hx)
    · rw [hasPerturbationBoundary_iff]
      exact ⟨by simp, by simp, pertS3_apply L, by simp⟩
  refine ⟨hex, fun θ3 v3 s3 w3 h ↦ ?_⟩
  rcases h with ⟨_, hθ3, hv3, hs3, hw3, hdθ3, hdv3, hds3, hdw3, hb⟩
  rcases hex with ⟨_, hθ3_0, hv3_0, hs3_0, hw3_0, hdθ3_0, hdv3_0, hds3_0, hdw3_0, hb0⟩
  rw [hasPerturbationBoundary_iff] at hb hb0
  rcases hb with ⟨hbθ3, hbv3, hbs3, hbw3⟩
  rcases hb0 with ⟨hbθ3_0, hbv3_0, hbs3_0, hbw3_0⟩
  have hEq_w3 := eqOn_of_derivWithin_eq_of_eq_right hL hw3 hw3_0
    (fun x hx ↦ by rw [hdw3 x hx, hdw3_0 x hx]) (hbw3.trans hbw3_0.symm)
  refine ⟨eqOn_of_derivWithin_eq_of_eq_zero hL hθ3 hθ3_0
      (fun x hx ↦ by rw [hdθ3 x hx, hdθ3_0 x hx]) (hbθ3.trans hbθ3_0.symm),
    eqOn_of_derivWithin_eq_of_eq_zero hL hv3 hv3_0
      (fun x hx ↦ by rw [hdv3 x hx, hdv3_0 x hx, hEq_w3 hx]) (hbv3.trans hbv3_0.symm),
    eqOn_of_derivWithin_eq_of_eq_right hL hs3 hs3_0
      (fun x hx ↦ by rw [hds3 x hx, hds3_0 x hx]) (hbs3.trans hbs3_0.symm),
    hEq_w3⟩

/-- Existence, $C^1([0, L])$ regularity, and uniqueness for the repaired exact 4th-order regular
perturbation IVP matching the $\varepsilon^4$ coefficient of `\eqref{eqn:ode}`. -/
theorem existsUnique_exactOrder4PerturbationSolution {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    IsExactOrder4PerturbationSolution L G B pTilde qTilde
      (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde)
      (pertV2 L G B pTilde qTilde) (exactPertV3 L G B pTilde qTilde)
      (exactPertTheta4 L G B pTilde qTilde) (exactPertV4 L G B pTilde qTilde)
      pertS4 (exactPertW4 L G B pTilde qTilde) ∧
    ∀ θ4 v4 s4 w4 : ℝ → ℝ, IsExactOrder4PerturbationSolution L G B pTilde qTilde
        (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde)
        (pertV2 L G B pTilde qTilde) (exactPertV3 L G B pTilde qTilde) θ4 v4 s4 w4 →
      Set.EqOn θ4 (exactPertTheta4 L G B pTilde qTilde) (Set.Icc 0 L) ∧
      Set.EqOn v4 (exactPertV4 L G B pTilde qTilde) (Set.Icc 0 L) ∧
      Set.EqOn s4 pertS4 (Set.Icc 0 L) ∧
      Set.EqOn w4 (exactPertW4 L G B pTilde qTilde) (Set.Icc 0 L) := by
  have h3 := (existsUnique_exactOrder3PerturbationSolution hL hGB hp hq).1
  have hs1 := (contDiffOn_pertS1 hL G B hp hq).continuousOn
  have hv1 := (contDiffOn_pertV1 hL G B hp hq).continuousOn
  have hv2 := (contDiffOn_pertV2 hL G B hp hq).continuousOn
  have hv3 := h3.2.2.1.continuousOn
  have hsrc : ContinuousOn
      (fun x ↦ (G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) (Set.Icc 0 L) :=
    ((continuousOn_const.mul hp).add (continuousOn_const.mul hq)).div_const (G ^ 2 + B ^ 2)
  have hθ_int : ContinuousOn (fun ξ ↦
      (2 * exactPertV3 L G B pTilde qTilde ξ -
        6 * pertV1 L G B pTilde qTilde ξ * pertV2 L G B pTilde qTilde ξ +
        4 * (pertV1 L G B pTilde qTilde ξ) ^ 3) * pertS1 L G B pTilde qTilde ξ) (Set.Icc 0 L) :=
    (((continuousOn_const.mul hv3).sub ((continuousOn_const.mul hv1).mul hv2)).add
      (continuousOn_const.mul (hv1.pow 3))).mul hs1
  have hw_int : ContinuousOn (fun ξ ↦
      (pertS1 L G B pTilde qTilde ξ) ^ 2 *
          (- 3 * pertV2 L G B pTilde qTilde ξ + 6 * (pertV1 L G B pTilde qTilde ξ) ^ 2) +
        ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) *
          (exactPertV3 L G B pTilde qTilde ξ -
            2 * pertV1 L G B pTilde qTilde ξ * pertV2 L G B pTilde qTilde ξ +
            (pertV1 L G B pTilde qTilde ξ) ^ 3)) (Set.Icc 0 L) :=
    ((hs1.pow 2).mul ((continuousOn_const.mul hv2).add (continuousOn_const.mul (hv1.pow 2)))).add
      (hsrc.mul ((hv3.sub ((continuousOn_const.mul hv1).mul hv2)).add (hv1.pow 3)))
  have hw4_cd := contDiffOn_integral_right_of_continuousOn_Icc hL hw_int
  have hv4_cd := contDiffOn_integral_zero_of_continuousOn_Icc hL hw4_cd.continuousOn
  have hθ4_cd := contDiffOn_integral_zero_of_continuousOn_Icc hL hθ_int
  have hex : IsExactOrder4PerturbationSolution L G B pTilde qTilde
      (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde)
      (pertV2 L G B pTilde qTilde) (exactPertV3 L G B pTilde qTilde)
      (exactPertTheta4 L G B pTilde qTilde) (exactPertV4 L G B pTilde qTilde)
      pertS4 (exactPertW4 L G B pTilde qTilde) := by
    refine ⟨hGB, hθ4_cd, hv4_cd, by rw [pertS4_def]; exact contDiffOn_const, hw4_cd,
      fun _ hx ↦ derivWithin_integral_zero_of_continuousOn_Icc hL hθ_int hx,
      fun _ hx ↦ derivWithin_integral_zero_of_continuousOn_Icc hL hw4_cd.continuousOn hx,
      ?_, fun _ hx ↦ derivWithin_integral_right_of_continuousOn_Icc hL hw_int hx, ?_⟩
    · intro x hx; rw [pertS4_def]
      exact (hasDerivWithinAt_const x (Set.Icc 0 L) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hL x hx)
    · rw [hasPerturbationBoundary_iff]
      exact ⟨by simp, by simp, pertS4_apply L, by simp⟩
  refine ⟨hex, fun θ4 v4 s4 w4 h ↦ ?_⟩
  rcases h with ⟨_, hθ4, hv4, hs4, hw4, hdθ4, hdv4, hds4, hdw4, hb⟩
  rcases hex with ⟨_, hθ4_0, hv4_0, hs4_0, hw4_0, hdθ4_0, hdv4_0, hds4_0, hdw4_0, hb0⟩
  rw [hasPerturbationBoundary_iff] at hb hb0
  rcases hb with ⟨hbθ4, hbv4, hbs4, hbw4⟩
  rcases hb0 with ⟨hbθ4_0, hbv4_0, hbs4_0, hbw4_0⟩
  have hEq_w4 := eqOn_of_derivWithin_eq_of_eq_right hL hw4 hw4_0
    (fun x hx ↦ by rw [hdw4 x hx, hdw4_0 x hx]) (hbw4.trans hbw4_0.symm)
  refine ⟨eqOn_of_derivWithin_eq_of_eq_zero hL hθ4 hθ4_0
      (fun x hx ↦ by rw [hdθ4 x hx, hdθ4_0 x hx]) (hbθ4.trans hbθ4_0.symm),
    eqOn_of_derivWithin_eq_of_eq_zero hL hv4 hv4_0
      (fun x hx ↦ by rw [hdv4 x hx, hdv4_0 x hx, hEq_w4 hx]) (hbv4.trans hbv4_0.symm),
    eqOn_of_derivWithin_eq_of_eq_right hL hs4 hs4_0
      (fun x hx ↦ by rw [hds4 x hx, hds4_0 x hx]) (hbs4.trans hbs4_0.symm),
    hEq_w4⟩

end Papers.arxiv_2101_09945

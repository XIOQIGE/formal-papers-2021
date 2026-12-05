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

public import Papers.arxiv_2101_09945.Model
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Regular Perturbation ODE Hierarchy and Explicit Integral Solutions

This module formalizes the linear perturbation ODE systems of Section 3.1
(``, `\eqref{eqn:ode0}`–`\eqref{eqn:per4}`) and Section 3.2
(`\eqref{eqn:v34}`) of Haruki Tadano, Yoshihiko Susuki, and Atsushi Ishigame, *Asymptotic
Assessment of Distribution Voltage Profile Using a Nonlinear ODE Model* (`arXiv:2101.09945v1`),
together with their canonical explicit integral formulas and recursive higher-order sequences.

## Main declarations

- `Papers.arxiv_2101_09945.HasPerturbationBoundary`, `Papers.arxiv_2101_09945.HasVWBoundary`:
  homogeneous boundary conditions $\theta_n(0) = v_n(0) = s_n(L) = w_n(L) = 0$ (`\eqref{eqn:ode0}`)
  and their $(v_n, w_n)$ restriction $v_n(0) = w_n(L) = 0$.
- `Papers.arxiv_2101_09945.IsOrder1PerturbationSolution`,
  `Papers.arxiv_2101_09945.IsOrder2PerturbationSolution`,
  `Papers.arxiv_2101_09945.IsOrder3PerturbationSolution`,
  `Papers.arxiv_2101_09945.IsOrder4PerturbationSolution`,
  `Papers.arxiv_2101_09945.IsHigherOrderVWSolution`: predicates for $C^1([0, L])$ solutions of
  the paper's explicit 1st- to 4th-order linear ODE systems (`\eqref{eqn:per1}`–`\eqref{eqn:per4}`)
  and $n$-th order ($n \ge 3$) $(v_n, w_n)$ system (`\eqref{eqn:v34}`), with $G^2 + B^2 \neq 0$.
- `Papers.arxiv_2101_09945.pertS1`..`pertV4`, `Papers.arxiv_2101_09945.pertVN`,
  `Papers.arxiv_2101_09945.pertWN`: canonical integral solutions up to 4th order and recursive
  $(v_n, w_n)$ sequences for all $n \in \mathbb{N}$.

## Source correspondence

- `` $\leftrightarrow$ `HasPerturbationBoundary`, `HasVWBoundary`
- ``..`` $\leftrightarrow$
  `IsOrder1PerturbationSolution`..`IsOrder4PerturbationSolution`, `pertS1`..`pertV4`
- `` $\leftrightarrow$ `IsHigherOrderVWSolution`, `pertVN`, `pertWN`

## Formalization notes

See `Papers/arxiv_2101_09945/PerturbationErrata.lean` and
`Papers/arxiv_2101_09945/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2101_09945

/-! ### Perturbation Boundary Conditions -/

/-- Homogeneous boundary conditions $\theta_n(0) = 0$, $v_n(0) = 0$, $s_n(L) = 0$, and
$w_n(L) = 0$ at $x = 0$ and $x = L$ for the $n$-th order perturbation terms ($n \ge 1$,
`\eqref{eqn:ode0}`). -/
def HasPerturbationBoundary (L : ℝ) (θn vn sn wn : ℝ → ℝ) : Prop :=
  θn 0 = 0 ∧ vn 0 = 0 ∧ sn L = 0 ∧ wn L = 0

theorem hasPerturbationBoundary_def (L : ℝ) (θn vn sn wn : ℝ → ℝ) :
    HasPerturbationBoundary L θn vn sn wn = (θn 0 = 0 ∧ vn 0 = 0 ∧ sn L = 0 ∧ wn L = 0) := by rfl

@[simp, grind =]
theorem hasPerturbationBoundary_iff (L : ℝ) (θn vn sn wn : ℝ → ℝ) :
    HasPerturbationBoundary L θn vn sn wn ↔ θn 0 = 0 ∧ vn 0 = 0 ∧ sn L = 0 ∧ wn L = 0 := by rfl

/-- Homogeneous boundary conditions $v_n(0) = 0$ and $w_n(L) = 0$ for the $n$-th order voltage
amplitude $v_n$ and voltage gradient $w_n$ (`\eqref{eqn:ode0}`, Theorem 3.3). -/
def HasVWBoundary (L : ℝ) (vn wn : ℝ → ℝ) : Prop := vn 0 = 0 ∧ wn L = 0

theorem hasVWBoundary_def (L : ℝ) (vn wn : ℝ → ℝ) :
    HasVWBoundary L vn wn = (vn 0 = 0 ∧ wn L = 0) := by rfl

@[simp, grind =]
theorem hasVWBoundary_iff (L : ℝ) (vn wn : ℝ → ℝ) :
    HasVWBoundary L vn wn ↔ vn 0 = 0 ∧ wn L = 0 := by rfl

/-- Any four-tuple $(\theta_n, v_n, s_n, w_n)$ satisfying `HasPerturbationBoundary` restricts to
`HasVWBoundary` on $(v_n, w_n)$. -/
theorem HasPerturbationBoundary.hasVWBoundary {L : ℝ} {θn vn sn wn : ℝ → ℝ}
    (h : HasPerturbationBoundary L θn vn sn wn) : HasVWBoundary L vn wn := ⟨h.2.1, h.2.2.2⟩

/-! ### Paper's Explicit Linear Perturbation ODE Systems (`\eqref{eqn:per1}`–`\eqref{eqn:v34}`) -/

/-- Predicate stating that $(\theta_1, v_1, s_1, w_1)$ is a $C^1([0, L])$ solution of the 1st-order
linear perturbation initial-value problem `\eqref{eqn:per1}` with boundary conditions
`\eqref{eqn:ode0}` on $[0, L]$ and nonvanishing admittance $G^2 + B^2 \neq 0$. -/
def IsOrder1PerturbationSolution (L G B : ℝ) (pTilde qTilde θ1 v1 s1 w1 : ℝ → ℝ) : Prop :=
  G ^ 2 + B ^ 2 ≠ 0 ∧
  ContDiffOn ℝ 1 θ1 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 v1 (Set.Icc 0 L) ∧
  ContDiffOn ℝ 1 s1 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 w1 (Set.Icc 0 L) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin θ1 (Set.Icc 0 L) x = - s1 x) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin v1 (Set.Icc 0 L) x = w1 x) ∧
  (∀ x ∈ Set.Icc 0 L,
    derivWithin s1 (Set.Icc 0 L) x = (B * pTilde x - G * qTilde x) / (G ^ 2 + B ^ 2)) ∧
  (∀ x ∈ Set.Icc 0 L,
    derivWithin w1 (Set.Icc 0 L) x = - (G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) ∧
  HasPerturbationBoundary L θ1 v1 s1 w1

theorem isOrder1PerturbationSolution_def (L G B : ℝ) (pTilde qTilde θ1 v1 s1 w1 : ℝ → ℝ) :
    IsOrder1PerturbationSolution L G B pTilde qTilde θ1 v1 s1 w1 =
      (G ^ 2 + B ^ 2 ≠ 0 ∧
      ContDiffOn ℝ 1 θ1 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 v1 (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 s1 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 w1 (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin θ1 (Set.Icc 0 L) x = - s1 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin v1 (Set.Icc 0 L) x = w1 x) ∧
      (∀ x ∈ Set.Icc 0 L,
        derivWithin s1 (Set.Icc 0 L) x = (B * pTilde x - G * qTilde x) / (G ^ 2 + B ^ 2)) ∧
      (∀ x ∈ Set.Icc 0 L,
        derivWithin w1 (Set.Icc 0 L) x = - (G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) ∧
      HasPerturbationBoundary L θ1 v1 s1 w1) := by rfl

@[simp, grind =]
theorem isOrder1PerturbationSolution_iff (L G B : ℝ) (pTilde qTilde θ1 v1 s1 w1 : ℝ → ℝ) :
    IsOrder1PerturbationSolution L G B pTilde qTilde θ1 v1 s1 w1 ↔
      G ^ 2 + B ^ 2 ≠ 0 ∧
      ContDiffOn ℝ 1 θ1 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 v1 (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 s1 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 w1 (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin θ1 (Set.Icc 0 L) x = - s1 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin v1 (Set.Icc 0 L) x = w1 x) ∧
      (∀ x ∈ Set.Icc 0 L,
        derivWithin s1 (Set.Icc 0 L) x = (B * pTilde x - G * qTilde x) / (G ^ 2 + B ^ 2)) ∧
      (∀ x ∈ Set.Icc 0 L,
        derivWithin w1 (Set.Icc 0 L) x = - (G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) ∧
      HasPerturbationBoundary L θ1 v1 s1 w1 := by rfl

/-- Predicate stating that $(\theta_2, v_2, s_2, w_2)$ is a $C^1([0, L])$ solution of the 2nd-order
linear perturbation initial-value problem `\eqref{eqn:per2}` with boundary conditions
`\eqref{eqn:ode0}` on $[0, L]$, given lower-order terms $(v_1, s_1)$ and $G^2 + B^2 \neq 0$. -/
def IsOrder2PerturbationSolution (L G B : ℝ) (pTilde qTilde v1 s1 θ2 v2 s2 w2 : ℝ → ℝ) : Prop :=
  G ^ 2 + B ^ 2 ≠ 0 ∧
  ContDiffOn ℝ 1 θ2 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 v2 (Set.Icc 0 L) ∧
  ContDiffOn ℝ 1 s2 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 w2 (Set.Icc 0 L) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin θ2 (Set.Icc 0 L) x = 2 * v1 x * s1 x) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin v2 (Set.Icc 0 L) x = w2 x) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin s2 (Set.Icc 0 L) x = 0) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin w2 (Set.Icc 0 L) x =
    (s1 x) ^ 2 + ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) * v1 x) ∧
  HasPerturbationBoundary L θ2 v2 s2 w2

theorem isOrder2PerturbationSolution_def (L G B : ℝ) (pTilde qTilde v1 s1 θ2 v2 s2 w2 : ℝ → ℝ) :
    IsOrder2PerturbationSolution L G B pTilde qTilde v1 s1 θ2 v2 s2 w2 =
      (G ^ 2 + B ^ 2 ≠ 0 ∧
      ContDiffOn ℝ 1 θ2 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 v2 (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 s2 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 w2 (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin θ2 (Set.Icc 0 L) x = 2 * v1 x * s1 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin v2 (Set.Icc 0 L) x = w2 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin s2 (Set.Icc 0 L) x = 0) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin w2 (Set.Icc 0 L) x =
        (s1 x) ^ 2 + ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) * v1 x) ∧
      HasPerturbationBoundary L θ2 v2 s2 w2) := by rfl

@[simp, grind =]
theorem isOrder2PerturbationSolution_iff (L G B : ℝ) (pTilde qTilde v1 s1 θ2 v2 s2 w2 : ℝ → ℝ) :
    IsOrder2PerturbationSolution L G B pTilde qTilde v1 s1 θ2 v2 s2 w2 ↔
      G ^ 2 + B ^ 2 ≠ 0 ∧
      ContDiffOn ℝ 1 θ2 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 v2 (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 s2 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 w2 (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin θ2 (Set.Icc 0 L) x = 2 * v1 x * s1 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin v2 (Set.Icc 0 L) x = w2 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin s2 (Set.Icc 0 L) x = 0) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin w2 (Set.Icc 0 L) x =
        (s1 x) ^ 2 + ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) * v1 x) ∧
      HasPerturbationBoundary L θ2 v2 s2 w2 := by rfl

/-- Predicate stating that $(\theta_3, v_3, s_3, w_3)$ is a $C^1([0, L])$ solution of the paper's
explicit 3rd-order linear perturbation initial-value problem `\eqref{eqn:per3}` with boundary
conditions `\eqref{eqn:ode0}` on $[0, L]$, given $(v_1, s_1, v_2)$ and $G^2 + B^2 \neq 0$. -/
def IsOrder3PerturbationSolution (L G B : ℝ) (pTilde qTilde v1 s1 v2 θ3 v3 s3 w3 : ℝ → ℝ) : Prop :=
  G ^ 2 + B ^ 2 ≠ 0 ∧
  ContDiffOn ℝ 1 θ3 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 v3 (Set.Icc 0 L) ∧
  ContDiffOn ℝ 1 s3 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 w3 (Set.Icc 0 L) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin θ3 (Set.Icc 0 L) x =
    4 * (v1 x) ^ 2 * s1 x + (2 * v2 x + (v1 x) ^ 2) * s1 x) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin v3 (Set.Icc 0 L) x = w3 x) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin s3 (Set.Icc 0 L) x = 0) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin w3 (Set.Icc 0 L) x =
    - 3 * (s1 x) ^ 2 * v1 x + ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) * v2 x) ∧
  HasPerturbationBoundary L θ3 v3 s3 w3

theorem isOrder3PerturbationSolution_def (L G B : ℝ)
    (pTilde qTilde v1 s1 v2 θ3 v3 s3 w3 : ℝ → ℝ) :
    IsOrder3PerturbationSolution L G B pTilde qTilde v1 s1 v2 θ3 v3 s3 w3 =
      (G ^ 2 + B ^ 2 ≠ 0 ∧
      ContDiffOn ℝ 1 θ3 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 v3 (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 s3 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 w3 (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin θ3 (Set.Icc 0 L) x =
        4 * (v1 x) ^ 2 * s1 x + (2 * v2 x + (v1 x) ^ 2) * s1 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin v3 (Set.Icc 0 L) x = w3 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin s3 (Set.Icc 0 L) x = 0) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin w3 (Set.Icc 0 L) x =
        - 3 * (s1 x) ^ 2 * v1 x + ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) * v2 x) ∧
      HasPerturbationBoundary L θ3 v3 s3 w3) := by rfl

@[simp, grind =]
theorem isOrder3PerturbationSolution_iff (L G B : ℝ)
    (pTilde qTilde v1 s1 v2 θ3 v3 s3 w3 : ℝ → ℝ) :
    IsOrder3PerturbationSolution L G B pTilde qTilde v1 s1 v2 θ3 v3 s3 w3 ↔
      G ^ 2 + B ^ 2 ≠ 0 ∧
      ContDiffOn ℝ 1 θ3 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 v3 (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 s3 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 w3 (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin θ3 (Set.Icc 0 L) x =
        4 * (v1 x) ^ 2 * s1 x + (2 * v2 x + (v1 x) ^ 2) * s1 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin v3 (Set.Icc 0 L) x = w3 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin s3 (Set.Icc 0 L) x = 0) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin w3 (Set.Icc 0 L) x =
        - 3 * (s1 x) ^ 2 * v1 x + ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) * v2 x) ∧
      HasPerturbationBoundary L θ3 v3 s3 w3 := by rfl

/-- Predicate stating that $(\theta_4, v_4, s_4, w_4)$ is a $C^1([0, L])$ solution of the paper's
explicit 4th-order linear perturbation initial-value problem `\eqref{eqn:per4}` with boundary
conditions `\eqref{eqn:ode0}` on $[0, L]$, given $(v_1, s_1, v_2, v_3)$ and $G^2 + B^2 \neq 0$. -/
def IsOrder4PerturbationSolution (L G B : ℝ)
    (pTilde qTilde v1 s1 v2 v3 θ4 v4 s4 w4 : ℝ → ℝ) : Prop :=
  G ^ 2 + B ^ 2 ≠ 0 ∧
  ContDiffOn ℝ 1 θ4 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 v4 (Set.Icc 0 L) ∧
  ContDiffOn ℝ 1 s4 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 w4 (Set.Icc 0 L) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin θ4 (Set.Icc 0 L) x =
    - 2 * v1 x * (4 * (v1 x) ^ 2 * s1 x + (2 * v2 x + (v1 x) ^ 2) * s1 x) -
      (2 * v2 x + (v1 x) ^ 2) * (2 * v1 x * s1 x) - 2 * (v3 x + v1 x * v2 x) * (- s1 x)) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin v4 (Set.Icc 0 L) x = w4 x) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin s4 (Set.Icc 0 L) x = 0) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin w4 (Set.Icc 0 L) x =
    - 3 * (s1 x) ^ 2 * v2 x + ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) * v3 x) ∧
  HasPerturbationBoundary L θ4 v4 s4 w4

theorem isOrder4PerturbationSolution_def (L G B : ℝ)
    (pTilde qTilde v1 s1 v2 v3 θ4 v4 s4 w4 : ℝ → ℝ) :
    IsOrder4PerturbationSolution L G B pTilde qTilde v1 s1 v2 v3 θ4 v4 s4 w4 =
      (G ^ 2 + B ^ 2 ≠ 0 ∧
      ContDiffOn ℝ 1 θ4 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 v4 (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 s4 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 w4 (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin θ4 (Set.Icc 0 L) x =
        - 2 * v1 x * (4 * (v1 x) ^ 2 * s1 x + (2 * v2 x + (v1 x) ^ 2) * s1 x) -
          (2 * v2 x + (v1 x) ^ 2) * (2 * v1 x * s1 x) - 2 * (v3 x + v1 x * v2 x) * (- s1 x)) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin v4 (Set.Icc 0 L) x = w4 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin s4 (Set.Icc 0 L) x = 0) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin w4 (Set.Icc 0 L) x =
        - 3 * (s1 x) ^ 2 * v2 x + ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) * v3 x) ∧
      HasPerturbationBoundary L θ4 v4 s4 w4) := by rfl

@[simp, grind =]
theorem isOrder4PerturbationSolution_iff (L G B : ℝ)
    (pTilde qTilde v1 s1 v2 v3 θ4 v4 s4 w4 : ℝ → ℝ) :
    IsOrder4PerturbationSolution L G B pTilde qTilde v1 s1 v2 v3 θ4 v4 s4 w4 ↔
      G ^ 2 + B ^ 2 ≠ 0 ∧
      ContDiffOn ℝ 1 θ4 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 v4 (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 s4 (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 w4 (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin θ4 (Set.Icc 0 L) x =
        - 2 * v1 x * (4 * (v1 x) ^ 2 * s1 x + (2 * v2 x + (v1 x) ^ 2) * s1 x) -
          (2 * v2 x + (v1 x) ^ 2) * (2 * v1 x * s1 x) - 2 * (v3 x + v1 x * v2 x) * (- s1 x)) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin v4 (Set.Icc 0 L) x = w4 x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin s4 (Set.Icc 0 L) x = 0) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin w4 (Set.Icc 0 L) x =
        - 3 * (s1 x) ^ 2 * v2 x + ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) * v3 x) ∧
      HasPerturbationBoundary L θ4 v4 s4 w4 := by rfl

/-- Predicate stating that $(v_n, w_n)$ is a $C^1([0, L])$ solution of the paper's $n$-th order
($n \ge 3$) voltage-gradient linear initial-value problem `\eqref{eqn:v34}` with boundary
conditions $v_n(0) = 0$ and $w_n(L) = 0$, given $s_1$, $v_{n-2}$, $v_{n-1}$, and
$G^2 + B^2 \neq 0$. -/
def IsHigherOrderVWSolution (L G B : ℝ)
    (pTilde qTilde s1 vPrev2 vPrev1 vn wn : ℝ → ℝ) : Prop :=
  G ^ 2 + B ^ 2 ≠ 0 ∧
  ContDiffOn ℝ 1 vn (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 wn (Set.Icc 0 L) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin vn (Set.Icc 0 L) x = wn x) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin wn (Set.Icc 0 L) x =
    - 3 * (s1 x) ^ 2 * vPrev2 x + ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) * vPrev1 x) ∧
  HasVWBoundary L vn wn

theorem isHigherOrderVWSolution_def (L G B : ℝ)
    (pTilde qTilde s1 vPrev2 vPrev1 vn wn : ℝ → ℝ) :
    IsHigherOrderVWSolution L G B pTilde qTilde s1 vPrev2 vPrev1 vn wn =
      (G ^ 2 + B ^ 2 ≠ 0 ∧
      ContDiffOn ℝ 1 vn (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 wn (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin vn (Set.Icc 0 L) x = wn x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin wn (Set.Icc 0 L) x =
        - 3 * (s1 x) ^ 2 * vPrev2 x +
          ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) * vPrev1 x) ∧
      HasVWBoundary L vn wn) := by rfl

@[simp, grind =]
theorem isHigherOrderVWSolution_iff (L G B : ℝ)
    (pTilde qTilde s1 vPrev2 vPrev1 vn wn : ℝ → ℝ) :
    IsHigherOrderVWSolution L G B pTilde qTilde s1 vPrev2 vPrev1 vn wn ↔
      G ^ 2 + B ^ 2 ≠ 0 ∧
      ContDiffOn ℝ 1 vn (Set.Icc 0 L) ∧ ContDiffOn ℝ 1 wn (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin vn (Set.Icc 0 L) x = wn x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin wn (Set.Icc 0 L) x =
        - 3 * (s1 x) ^ 2 * vPrev2 x +
          ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) * vPrev1 x) ∧
      HasVWBoundary L vn wn := by rfl

/-- Every solution $(\theta_3, v_3, s_3, w_3)$ of the 3rd-order linear perturbation problem
`\eqref{eqn:per3}` restricts on $(v_3, w_3)$ to a solution of `\eqref{eqn:v34}` with
$(v_{n-2}, v_{n-1}) = (v_1, v_2)$. -/
theorem IsOrder3PerturbationSolution.isHigherOrderVWSolution {L G B : ℝ}
    {pTilde qTilde v1 s1 v2 θ3 v3 s3 w3 : ℝ → ℝ}
    (h : IsOrder3PerturbationSolution L G B pTilde qTilde v1 s1 v2 θ3 v3 s3 w3) :
    IsHigherOrderVWSolution L G B pTilde qTilde s1 v1 v2 v3 w3 :=
  ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.hasVWBoundary⟩

/-- Every solution $(\theta_4, v_4, s_4, w_4)$ of the 4th-order linear perturbation problem
`\eqref{eqn:per4}` restricts on $(v_4, w_4)$ to a solution of `\eqref{eqn:v34}` with
$(v_{n-2}, v_{n-1}) = (v_2, v_3)$. -/
theorem IsOrder4PerturbationSolution.isHigherOrderVWSolution {L G B : ℝ}
    {pTilde qTilde v1 s1 v2 v3 θ4 v4 s4 w4 : ℝ → ℝ}
    (h : IsOrder4PerturbationSolution L G B pTilde qTilde v1 s1 v2 v3 θ4 v4 s4 w4) :
    IsHigherOrderVWSolution L G B pTilde qTilde s1 v2 v3 v4 w4 :=
  ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.hasVWBoundary⟩

/-! ### Explicit Integral Solutions for Orders 1 to 4 and Higher-Order Recursion -/

/-- Canonical 1st-order ancillary-$s$ perturbation solution
$s_1(x) := \int_L^x \frac{B \tilde{p}(\xi) - G \tilde{q}(\xi)}{G^2 + B^2}\,d\xi$
(`\eqref{eqn:per1}`). -/
noncomputable def pertS1 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in L..x, (B * pTilde ξ - G * qTilde ξ) / (G ^ 2 + B ^ 2)

theorem pertS1_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertS1 L G B pTilde qTilde =
      fun x ↦ ∫ ξ in L..x, (B * pTilde ξ - G * qTilde ξ) / (G ^ 2 + B ^ 2) := by rfl

@[simp, grind =]
theorem pertS1_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    pertS1 L G B pTilde qTilde x =
      ∫ ξ in L..x, (B * pTilde ξ - G * qTilde ξ) / (G ^ 2 + B ^ 2) := by rfl

theorem pertS1_self (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertS1 L G B pTilde qTilde L = 0 := by simp

/-- Canonical 1st-order voltage-gradient perturbation solution
$w_1(x) := \int_L^x -\frac{G \tilde{p}(\xi) + B \tilde{q}(\xi)}{G^2 + B^2}\,d\xi$
(`\eqref{eqn:per1}`). -/
noncomputable def pertW1 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in L..x, - (G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)

theorem pertW1_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertW1 L G B pTilde qTilde =
      fun x ↦ ∫ ξ in L..x, - (G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2) := by rfl

@[simp, grind =]
theorem pertW1_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    pertW1 L G B pTilde qTilde x =
      ∫ ξ in L..x, - (G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2) := by rfl

theorem pertW1_self (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertW1 L G B pTilde qTilde L = 0 := by simp

/-- Canonical 1st-order voltage-phase perturbation solution
$\theta_1(x) := \int_0^x -s_1(\xi)\,d\xi$ (`\eqref{eqn:per1}`). -/
noncomputable def pertTheta1 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, - pertS1 L G B pTilde qTilde ξ

theorem pertTheta1_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertTheta1 L G B pTilde qTilde =
      fun x ↦ ∫ ξ in (0 : ℝ)..x, - pertS1 L G B pTilde qTilde ξ := by rfl

@[simp, grind =]
theorem pertTheta1_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    pertTheta1 L G B pTilde qTilde x =
      ∫ ξ in (0 : ℝ)..x, - pertS1 L G B pTilde qTilde ξ := by rfl

theorem pertTheta1_zero (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertTheta1 L G B pTilde qTilde 0 = 0 := by simp

/-- Canonical 1st-order voltage-amplitude perturbation solution
$v_1(x) := \int_0^x w_1(\xi)\,d\xi$ (`\eqref{eqn:per1}`). -/
noncomputable def pertV1 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, pertW1 L G B pTilde qTilde ξ

theorem pertV1_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertV1 L G B pTilde qTilde = fun x ↦ ∫ ξ in (0 : ℝ)..x, pertW1 L G B pTilde qTilde ξ := by rfl

@[simp, grind =]
theorem pertV1_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    pertV1 L G B pTilde qTilde x = ∫ ξ in (0 : ℝ)..x, pertW1 L G B pTilde qTilde ξ := by rfl

theorem pertV1_zero (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertV1 L G B pTilde qTilde 0 = 0 := by simp

/-- Canonical 2nd-order ancillary-$s$ perturbation solution $s_2(x) := 0$ (`\eqref{eqn:per2}`). -/
def pertS2 : ℝ → ℝ := fun _ ↦ 0

theorem pertS2_def : pertS2 = fun _ ↦ 0 := by rfl

@[simp, grind =]
theorem pertS2_apply (x : ℝ) : pertS2 x = 0 := by rfl

/-- Canonical 2nd-order voltage-gradient perturbation solution
$w_2(x) := \int_L^x \left(s_1(\xi)^2 + \frac{G \tilde{p}(\xi) + B \tilde{q}(\xi)}{G^2 + B^2}
v_1(\xi)\right) d\xi$ (`\eqref{eqn:per2}`). -/
noncomputable def pertW2 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in L..x, (pertS1 L G B pTilde qTilde ξ) ^ 2 +
    ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) * pertV1 L G B pTilde qTilde ξ

theorem pertW2_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertW2 L G B pTilde qTilde = fun x ↦ ∫ ξ in L..x, (pertS1 L G B pTilde qTilde ξ) ^ 2 +
      ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) * pertV1 L G B pTilde qTilde ξ := by rfl

@[simp, grind =]
theorem pertW2_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    pertW2 L G B pTilde qTilde x = ∫ ξ in L..x, (pertS1 L G B pTilde qTilde ξ) ^ 2 +
      ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) * pertV1 L G B pTilde qTilde ξ := by rfl

theorem pertW2_self (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertW2 L G B pTilde qTilde L = 0 := by simp

/-- Canonical 2nd-order voltage-phase perturbation solution
$\theta_2(x) := \int_0^x 2 v_1(\xi) s_1(\xi)\,d\xi$ (`\eqref{eqn:per2}`). -/
noncomputable def pertTheta2 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, 2 * pertV1 L G B pTilde qTilde ξ * pertS1 L G B pTilde qTilde ξ

theorem pertTheta2_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertTheta2 L G B pTilde qTilde =
      fun x ↦ ∫ ξ in (0 : ℝ)..x,
        2 * pertV1 L G B pTilde qTilde ξ * pertS1 L G B pTilde qTilde ξ := by rfl

@[simp, grind =]
theorem pertTheta2_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    pertTheta2 L G B pTilde qTilde x =
      ∫ ξ in (0 : ℝ)..x, 2 * pertV1 L G B pTilde qTilde ξ * pertS1 L G B pTilde qTilde ξ := by rfl

theorem pertTheta2_zero (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertTheta2 L G B pTilde qTilde 0 = 0 := by simp

/-- Canonical 2nd-order voltage-amplitude perturbation solution
$v_2(x) := \int_0^x w_2(\xi)\,d\xi$ (`\eqref{eqn:per2}`). -/
noncomputable def pertV2 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, pertW2 L G B pTilde qTilde ξ

theorem pertV2_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertV2 L G B pTilde qTilde = fun x ↦ ∫ ξ in (0 : ℝ)..x, pertW2 L G B pTilde qTilde ξ := by rfl

@[simp, grind =]
theorem pertV2_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    pertV2 L G B pTilde qTilde x = ∫ ξ in (0 : ℝ)..x, pertW2 L G B pTilde qTilde ξ := by rfl

theorem pertV2_zero (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertV2 L G B pTilde qTilde 0 = 0 := by simp

/-- Canonical 3rd-order ancillary-$s$ perturbation solution $s_3(x) := 0$ (`\eqref{eqn:per3}`). -/
def pertS3 : ℝ → ℝ := fun _ ↦ 0

theorem pertS3_def : pertS3 = fun _ ↦ 0 := by rfl

@[simp, grind =]
theorem pertS3_apply (x : ℝ) : pertS3 x = 0 := by rfl

/-- Canonical 3rd-order voltage-gradient solution of `\eqref{eqn:per3}`. -/
noncomputable def pertW3 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in L..x, - 3 * (pertS1 L G B pTilde qTilde ξ) ^ 2 * pertV1 L G B pTilde qTilde ξ +
    ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) * pertV2 L G B pTilde qTilde ξ

theorem pertW3_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertW3 L G B pTilde qTilde = fun x ↦ ∫ ξ in L..x,
      - 3 * (pertS1 L G B pTilde qTilde ξ) ^ 2 * pertV1 L G B pTilde qTilde ξ +
        ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) * pertV2 L G B pTilde qTilde ξ := by rfl

@[simp, grind =]
theorem pertW3_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    pertW3 L G B pTilde qTilde x = ∫ ξ in L..x,
      - 3 * (pertS1 L G B pTilde qTilde ξ) ^ 2 * pertV1 L G B pTilde qTilde ξ +
        ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) * pertV2 L G B pTilde qTilde ξ := by rfl

theorem pertW3_self (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertW3 L G B pTilde qTilde L = 0 := by simp

/-- Canonical 3rd-order voltage-phase solution of `\eqref{eqn:per3}`. -/
noncomputable def pertTheta3 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, 4 * (pertV1 L G B pTilde qTilde ξ) ^ 2 * pertS1 L G B pTilde qTilde ξ +
    (2 * pertV2 L G B pTilde qTilde ξ + (pertV1 L G B pTilde qTilde ξ) ^ 2) *
      pertS1 L G B pTilde qTilde ξ

theorem pertTheta3_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertTheta3 L G B pTilde qTilde = fun x ↦ ∫ ξ in (0 : ℝ)..x,
      4 * (pertV1 L G B pTilde qTilde ξ) ^ 2 * pertS1 L G B pTilde qTilde ξ +
        (2 * pertV2 L G B pTilde qTilde ξ + (pertV1 L G B pTilde qTilde ξ) ^ 2) *
          pertS1 L G B pTilde qTilde ξ := by rfl

@[simp, grind =]
theorem pertTheta3_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    pertTheta3 L G B pTilde qTilde x = ∫ ξ in (0 : ℝ)..x,
      4 * (pertV1 L G B pTilde qTilde ξ) ^ 2 * pertS1 L G B pTilde qTilde ξ +
        (2 * pertV2 L G B pTilde qTilde ξ + (pertV1 L G B pTilde qTilde ξ) ^ 2) *
          pertS1 L G B pTilde qTilde ξ := by rfl

theorem pertTheta3_zero (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertTheta3 L G B pTilde qTilde 0 = 0 := by simp

/-- Canonical 3rd-order voltage-amplitude solution of `\eqref{eqn:per3}`. -/
noncomputable def pertV3 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, pertW3 L G B pTilde qTilde ξ

theorem pertV3_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertV3 L G B pTilde qTilde = fun x ↦ ∫ ξ in (0 : ℝ)..x, pertW3 L G B pTilde qTilde ξ := by rfl

@[simp, grind =]
theorem pertV3_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    pertV3 L G B pTilde qTilde x = ∫ ξ in (0 : ℝ)..x, pertW3 L G B pTilde qTilde ξ := by rfl

theorem pertV3_zero (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertV3 L G B pTilde qTilde 0 = 0 := by simp

/-- Canonical 4th-order ancillary-$s$ perturbation solution $s_4(x) := 0$ (`\eqref{eqn:per4}`). -/
def pertS4 : ℝ → ℝ := fun _ ↦ 0

theorem pertS4_def : pertS4 = fun _ ↦ 0 := by rfl

@[simp, grind =]
theorem pertS4_apply (x : ℝ) : pertS4 x = 0 := by rfl

/-- Canonical 4th-order voltage-gradient solution of `\eqref{eqn:per4}`. -/
noncomputable def pertW4 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in L..x, - 3 * (pertS1 L G B pTilde qTilde ξ) ^ 2 * pertV2 L G B pTilde qTilde ξ +
    ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) * pertV3 L G B pTilde qTilde ξ

theorem pertW4_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertW4 L G B pTilde qTilde = fun x ↦ ∫ ξ in L..x,
      - 3 * (pertS1 L G B pTilde qTilde ξ) ^ 2 * pertV2 L G B pTilde qTilde ξ +
        ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) * pertV3 L G B pTilde qTilde ξ := by rfl

@[simp, grind =]
theorem pertW4_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    pertW4 L G B pTilde qTilde x = ∫ ξ in L..x,
      - 3 * (pertS1 L G B pTilde qTilde ξ) ^ 2 * pertV2 L G B pTilde qTilde ξ +
        ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) * pertV3 L G B pTilde qTilde ξ := by rfl

theorem pertW4_self (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertW4 L G B pTilde qTilde L = 0 := by simp

/-- Canonical 4th-order voltage-phase solution of `\eqref{eqn:per4}`. -/
noncomputable def pertTheta4 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x,
    - 2 * pertV1 L G B pTilde qTilde ξ *
        (4 * (pertV1 L G B pTilde qTilde ξ) ^ 2 * pertS1 L G B pTilde qTilde ξ +
          (2 * pertV2 L G B pTilde qTilde ξ + (pertV1 L G B pTilde qTilde ξ) ^ 2) *
            pertS1 L G B pTilde qTilde ξ) -
      (2 * pertV2 L G B pTilde qTilde ξ + (pertV1 L G B pTilde qTilde ξ) ^ 2) *
        (2 * pertV1 L G B pTilde qTilde ξ * pertS1 L G B pTilde qTilde ξ) -
      2 * (pertV3 L G B pTilde qTilde ξ +
        pertV1 L G B pTilde qTilde ξ * pertV2 L G B pTilde qTilde ξ) *
        (- pertS1 L G B pTilde qTilde ξ)

theorem pertTheta4_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertTheta4 L G B pTilde qTilde = fun x ↦ ∫ ξ in (0 : ℝ)..x,
      - 2 * pertV1 L G B pTilde qTilde ξ *
          (4 * (pertV1 L G B pTilde qTilde ξ) ^ 2 * pertS1 L G B pTilde qTilde ξ +
            (2 * pertV2 L G B pTilde qTilde ξ + (pertV1 L G B pTilde qTilde ξ) ^ 2) *
              pertS1 L G B pTilde qTilde ξ) -
        (2 * pertV2 L G B pTilde qTilde ξ + (pertV1 L G B pTilde qTilde ξ) ^ 2) *
          (2 * pertV1 L G B pTilde qTilde ξ * pertS1 L G B pTilde qTilde ξ) -
        2 * (pertV3 L G B pTilde qTilde ξ +
          pertV1 L G B pTilde qTilde ξ * pertV2 L G B pTilde qTilde ξ) *
          (- pertS1 L G B pTilde qTilde ξ) := by rfl

@[simp, grind =]
theorem pertTheta4_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    pertTheta4 L G B pTilde qTilde x = ∫ ξ in (0 : ℝ)..x,
      - 2 * pertV1 L G B pTilde qTilde ξ *
          (4 * (pertV1 L G B pTilde qTilde ξ) ^ 2 * pertS1 L G B pTilde qTilde ξ +
            (2 * pertV2 L G B pTilde qTilde ξ + (pertV1 L G B pTilde qTilde ξ) ^ 2) *
              pertS1 L G B pTilde qTilde ξ) -
        (2 * pertV2 L G B pTilde qTilde ξ + (pertV1 L G B pTilde qTilde ξ) ^ 2) *
          (2 * pertV1 L G B pTilde qTilde ξ * pertS1 L G B pTilde qTilde ξ) -
        2 * (pertV3 L G B pTilde qTilde ξ +
          pertV1 L G B pTilde qTilde ξ * pertV2 L G B pTilde qTilde ξ) *
          (- pertS1 L G B pTilde qTilde ξ) := by rfl

theorem pertTheta4_zero (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertTheta4 L G B pTilde qTilde 0 = 0 := by simp

/-- Canonical 4th-order voltage-amplitude solution of `\eqref{eqn:per4}`. -/
noncomputable def pertV4 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, pertW4 L G B pTilde qTilde ξ

theorem pertV4_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertV4 L G B pTilde qTilde = fun x ↦ ∫ ξ in (0 : ℝ)..x, pertW4 L G B pTilde qTilde ξ := by rfl

@[simp, grind =]
theorem pertV4_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    pertV4 L G B pTilde qTilde x = ∫ ξ in (0 : ℝ)..x, pertW4 L G B pTilde qTilde ξ := by rfl

theorem pertV4_zero (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertV4 L G B pTilde qTilde 0 = 0 := by simp

/-- Recursive sequence of $n$-th order voltage-amplitude perturbation terms $v_n : \mathbb{R} \to
\mathbb{R}$ for all $n \in \mathbb{N}$: $v_0(x) = 1$, $v_1 = \mathrm{pertV1}$,
$v_2 = \mathrm{pertV2}$, and for $n + 3 \ge 3$, $v_{n+3}$ is obtained by integrating
`\eqref{eqn:v34}` from $v_{n+1}$ and $v_{n+2}$. -/
noncomputable def pertVN (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | 1 => pertV1 L G B pTilde qTilde
  | 2 => pertV2 L G B pTilde qTilde
  | n + 3 =>
    let vPrev2 := pertVN L G B pTilde qTilde (n + 1)
    let vPrev1 := pertVN L G B pTilde qTilde (n + 2)
    fun x ↦ ∫ ξ in (0 : ℝ)..x, ∫ η in L..ξ,
      - 3 * (pertS1 L G B pTilde qTilde η) ^ 2 * vPrev2 η +
        ((G * pTilde η + B * qTilde η) / (G ^ 2 + B ^ 2)) * vPrev1 η

theorem pertVN_zero_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertVN L G B pTilde qTilde 0 = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem pertVN_zero (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    pertVN L G B pTilde qTilde 0 x = 1 := by rfl

@[simp, grind =]
theorem pertVN_one (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertVN L G B pTilde qTilde 1 = pertV1 L G B pTilde qTilde := by rfl

@[simp, grind =]
theorem pertVN_two (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertVN L G B pTilde qTilde 2 = pertV2 L G B pTilde qTilde := by rfl

theorem pertVN_three (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertVN L G B pTilde qTilde 3 = pertV3 L G B pTilde qTilde := by rfl

theorem pertVN_four (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertVN L G B pTilde qTilde 4 = pertV4 L G B pTilde qTilde := by rfl

/-- Sequence of $n$-th order voltage-gradient perturbation terms $w_n : \mathbb{R} \to \mathbb{R}$
for all $n \in \mathbb{N}$ solving `\eqref{eqn:v34}` for $n \ge 3$. -/
noncomputable def pertWN (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | 1 => pertW1 L G B pTilde qTilde
  | 2 => pertW2 L G B pTilde qTilde
  | n + 3 =>
    fun x ↦ ∫ ξ in L..x,
      - 3 * (pertS1 L G B pTilde qTilde ξ) ^ 2 * pertVN L G B pTilde qTilde (n + 1) ξ +
        ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) * pertVN L G B pTilde qTilde (n + 2) ξ

theorem pertWN_zero_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertWN L G B pTilde qTilde 0 = fun _ ↦ 0 := by rfl

@[simp, grind =]
theorem pertWN_zero (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    pertWN L G B pTilde qTilde 0 x = 0 := by rfl

@[simp, grind =]
theorem pertWN_one (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertWN L G B pTilde qTilde 1 = pertW1 L G B pTilde qTilde := by rfl

@[simp, grind =]
theorem pertWN_two (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertWN L G B pTilde qTilde 2 = pertW2 L G B pTilde qTilde := by rfl

theorem pertWN_three (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertWN L G B pTilde qTilde 3 = pertW3 L G B pTilde qTilde := by rfl

theorem pertWN_four (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) :
    pertWN L G B pTilde qTilde 4 = pertW4 L G B pTilde qTilde := by rfl

theorem pertWN_add_three_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (n : ℕ) :
    pertWN L G B pTilde qTilde (n + 3) = fun x ↦ ∫ ξ in L..x,
      - 3 * (pertS1 L G B pTilde qTilde ξ) ^ 2 * pertVN L G B pTilde qTilde (n + 1) ξ +
        ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) *
          pertVN L G B pTilde qTilde (n + 2) ξ := by rfl

theorem pertWN_add_three (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    pertWN L G B pTilde qTilde (n + 3) x = ∫ ξ in L..x,
      - 3 * (pertS1 L G B pTilde qTilde ξ) ^ 2 * pertVN L G B pTilde qTilde (n + 1) ξ +
        ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) *
          pertVN L G B pTilde qTilde (n + 2) ξ := by rfl

theorem pertVN_add_three_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (n : ℕ) :
    pertVN L G B pTilde qTilde (n + 3) =
      fun x ↦ ∫ ξ in (0 : ℝ)..x, pertWN L G B pTilde qTilde (n + 3) ξ := by rfl

theorem pertVN_add_three (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    pertVN L G B pTilde qTilde (n + 3) x =
      ∫ ξ in (0 : ℝ)..x, pertWN L G B pTilde qTilde (n + 3) ξ := by rfl

theorem pertVN_eval_zero (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    pertVN L G B pTilde qTilde n 0 = 0 := by
  rcases n with _ | _ | _ | k; · omega
  all_goals simp [pertVN_add_three]

theorem pertWN_eval_self (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (n : ℕ) :
    pertWN L G B pTilde qTilde n L = 0 := by
  rcases n with _ | _ | _ | k <;> simp [pertWN_add_three]

end Papers.arxiv_2101_09945

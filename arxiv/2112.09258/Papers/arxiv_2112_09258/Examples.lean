module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavel B. Dubovski and Jeffrey Slepoi,
"Dual Approach as Empirical Reliability for Fractional Differential Equations",
arXiv:2112.09258 (v1), https://arxiv.org/abs/2112.09258 (published in Journal of Physics:
Conference Series 2099 (2021) 012004, DOI: 10.1088/174206596/2099/1/012004).
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.FractionalCalculus.CaputoRepresentations
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2112_09258.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Linear and Quasilinear Fractional Differential Equation Examples

Formalizes the benchmark linear and quasilinear Caputo fractional differential equations and exact
analytic power-function solutions from Sections 5 and 6 of Pavel B. Dubovski and Jeffrey Slepoi,
*Dual Approach as Empirical Reliability for Fractional Differential Equations*
(`arXiv:2112.09258v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Section 5 linear equations and exact power solutions**:
  - `Papers.arxiv_2112_09258.isEq5_0SolutionOn`, `Papers.arxiv_2112_09258.isSolution_eq5_0`:
    general half-order linear equation $K(x) D^{1/2} u(x) - u(x) + x^\beta - K(x) D^{1/2} x^\beta
    = 0$ and its exact solution $u(x) = x^\beta$.
  - `Papers.arxiv_2112_09258.isEq5_1aSolutionOn`,
    `Papers.arxiv_2112_09258.beta_half_six_fifths_identity`,
    `Papers.arxiv_2112_09258.isSolution_eq5_1a`: Beta-function coefficient reduction and exact
    solution $u(x) = x^{6/5}$ on $[0, \infty)$ for the smooth-derivative case.
  - `Papers.arxiv_2112_09258.isEq5_1bSolutionOn`, `Papers.arxiv_2112_09258.isSolution_eq5_1b`,
    `Papers.arxiv_2112_09258.not_isSolution_eq5_1b_at_zero`: singular square-root case
    $u(x) = x^{1/2}$, solved pointwise on $(0, \infty)$ while failing at $x = 0$ where
    $D^{1/2}(x^{1/2})(0) = 0 \ne \sqrt{\pi}/2$.
  - `Papers.arxiv_2112_09258.isEq5_2aSolutionOn`, `Papers.arxiv_2112_09258.isSolution_eq5_2a`:
    variable-coefficient linear case with exact solution $u(x) = x$ on $[0, \infty)$.
  - `Papers.arxiv_2112_09258.isEq5_2bSolutionOn`, `Papers.arxiv_2112_09258.isSolution_eq5_2b`:
    variable-coefficient linear case with exact solution $u(x) = x^2$ on $[0, \infty)$.
- **Section 6 quasilinear and semilinear equations and exact solutions**:
  - `Papers.arxiv_2112_09258.isExample6_1SolutionOn`: three-order quasilinear equation
    $D^{3/10} u + x D^{7/10} u + \cos(u) D^{9/10} u + \sin(x) = u^2 + \tan(u)$ with $u(0) = 0$.
  - `Papers.arxiv_2112_09258.isExample6_1aSolutionOn`,
    `Papers.arxiv_2112_09258.isSolution_example6_1a`: modified three-order quasilinear equation
    and exact solution $u(x) = -x^2$ on $[0, \infty)$.
  - `Papers.arxiv_2112_09258.isExample6_2SolutionOn`: higher-order quasilinear equation
    $x u(x) D^{13/10} u(x) + e^x D^{17/10} u(x) - 40 x^4 = \sin(u(x))$ with $u(0) = u'(0) = 0$.
  - `Papers.arxiv_2112_09258.isExample6_3badSolutionOn`,
    `Papers.arxiv_2112_09258.isExample6_3SolutionOn`: mixed-band semilinear equations combining
    orders $17/10 \in (1, 2)$ and $3/10 \in (0, 1)$.
  - `Papers.arxiv_2112_09258.isExample6_3chkSolutionOn`,
    `Papers.arxiv_2112_09258.isSolution_example6_3chk`: modified mixed-band semilinear equation
    and exact cubic solution $u(x) = x^3$ on $[0, \infty)$.

## Source correspondence

* `Dubovski-Slepoi.Reliability_-_Copy.tex` (`arXiv:2112.09258v1`):
  - Section 5 (`\label{SectFailedExamples}`, lines 260–315):
    - Equation (12) (`\label{5-0}`, line 265): `Papers.arxiv_2112_09258.isEq5_0SolutionOn`,
      `Papers.arxiv_2112_09258.isEq5_0SolutionOn_def`,
      `Papers.arxiv_2112_09258.isEq5_0SolutionOn_iff`,
      `Papers.arxiv_2112_09258.isSolution_eq5_0`.
    - Equation (13) (`\label{5-1a}`, line 271): `Papers.arxiv_2112_09258.isEq5_1aSolutionOn`,
      `Papers.arxiv_2112_09258.isEq5_1aSolutionOn_def`,
      `Papers.arxiv_2112_09258.isEq5_1aSolutionOn_iff`,
      `Papers.arxiv_2112_09258.beta_half_six_fifths_identity`,
      `Papers.arxiv_2112_09258.isSolution_eq5_1a`.
    - Equation (14) (`\label{5-1b}`, line 275): `Papers.arxiv_2112_09258.isEq5_1bSolutionOn`,
      `Papers.arxiv_2112_09258.isEq5_1bSolutionOn_def`,
      `Papers.arxiv_2112_09258.isEq5_1bSolutionOn_iff`,
      `Papers.arxiv_2112_09258.isSolution_eq5_1b`,
      `Papers.arxiv_2112_09258.not_isSolution_eq5_1b_at_zero`.
    - Equation (15) (`\label{5-2a}`, line 295): `Papers.arxiv_2112_09258.isEq5_2aSolutionOn`,
      `Papers.arxiv_2112_09258.isEq5_2aSolutionOn_def`,
      `Papers.arxiv_2112_09258.isEq5_2aSolutionOn_iff`,
      `Papers.arxiv_2112_09258.isSolution_eq5_2a`.
    - Equation (16) (`\label{5-2b}`, line 299): `Papers.arxiv_2112_09258.isEq5_2bSolutionOn`,
      `Papers.arxiv_2112_09258.isEq5_2bSolutionOn_def`,
      `Papers.arxiv_2112_09258.isEq5_2bSolutionOn_iff`,
      `Papers.arxiv_2112_09258.isSolution_eq5_2b`.
  - Section 6 (`\label{SectExamples}`, lines 318–440):
    - Equation (19) (`\label{Example1}`, line 323):
      `Papers.arxiv_2112_09258.isExample6_1SolutionOn`,
      `Papers.arxiv_2112_09258.isExample6_1SolutionOn_def`,
      `Papers.arxiv_2112_09258.isExample6_1SolutionOn_iff`.
    - Equation (20) (`\label{Example1a}`, lines 363–365):
      `Papers.arxiv_2112_09258.isExample6_1aSolutionOn`,
      `Papers.arxiv_2112_09258.isExample6_1aSolutionOn_def`,
      `Papers.arxiv_2112_09258.isExample6_1aSolutionOn_iff`,
      `Papers.arxiv_2112_09258.isSolution_example6_1a`.
    - Equation (21) (`\label{Example2}`, line 395):
      `Papers.arxiv_2112_09258.isExample6_2SolutionOn`,
      `Papers.arxiv_2112_09258.isExample6_2SolutionOn_def`,
      `Papers.arxiv_2112_09258.isExample6_2SolutionOn_iff`.
    - Equations (22)–(23) (`\label{Example3bad}`, line 407; `\label{Example3}`, line 420):
      `Papers.arxiv_2112_09258.isExample6_3badSolutionOn`,
      `Papers.arxiv_2112_09258.isExample6_3badSolutionOn_def`,
      `Papers.arxiv_2112_09258.isExample6_3badSolutionOn_iff`,
      `Papers.arxiv_2112_09258.isExample6_3SolutionOn`,
      `Papers.arxiv_2112_09258.isExample6_3SolutionOn_def`,
      `Papers.arxiv_2112_09258.isExample6_3SolutionOn_iff`.
    - Equation (24) (`\label{Example3chk}`, line 437):
      `Papers.arxiv_2112_09258.isExample6_3chkSolutionOn`,
      `Papers.arxiv_2112_09258.isExample6_3chkSolutionOn_def`,
      `Papers.arxiv_2112_09258.isExample6_3chkSolutionOn_iff`,
      `Papers.arxiv_2112_09258.isSolution_example6_3chk`.

## Formalization Notes

None (Equation (20) includes the exact $\Gamma(0.7)$ denominator in the
$x^{1.7}$ forcing term, whereas the inline remark immediately preceding it omits $\Gamma(0.7)$).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2112_09258

/-! ### Private Fractional-Power and Gamma Recurrence Helpers -/

private lemma caputoDerivPaper_rpow_of_lt_one (α β : ℝ) {x : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hαβ : α < β) (hx : 0 ≤ x) :
    caputoDerivPaper α (fun t ↦ t ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) * x ^ (β - α) := by
  rw [caputoDerivPaper_eq_caputoDerivOrder le_rfl (by norm_num; exact hα0)
    (by norm_num; exact hα1)]
  have heq : (fun t : ℝ ↦ t ^ β) = fun t : ℝ ↦ (t - 0) ^ β := by
    ext t; rw [sub_zero]
  rw [heq, caputoDerivOrder_sub_rpow_of_le (by norm_num; exact hα1)
    (by norm_num; exact hα0.trans_lt hαβ) hαβ hx, sub_zero]

private lemma caputoDerivPaper_pow_of_lt_one (α : ℝ) (k : ℕ) {x : ℝ}
    (hk : 1 ≤ k) (hα0 : 0 ≤ α) (hα1 : α < 1) (hx : 0 ≤ x) :
    caputoDerivPaper α (fun t ↦ t ^ k) x =
      (k.factorial : ℝ) / Real.Gamma ((k : ℝ) + 1 - α) * x ^ ((k : ℝ) - α) := by
  rw [caputoDerivPaper_eq_caputoDerivOrder le_rfl (by norm_num; exact hα0)
    (by norm_num; exact hα1)]
  have heq : (fun t : ℝ ↦ t ^ k) = fun t : ℝ ↦ (t - 0) ^ k := by
    ext t; rw [sub_zero]
  rw [heq, caputoDerivOrder_sub_pow_of_le hk (by norm_num; exact hα1) hx, sub_zero]

private lemma caputoDerivPaper_pow_of_one_le_lt_two (α : ℝ) (k : ℕ) {x : ℝ}
    (hk : 2 ≤ k) (hα1 : 1 ≤ α) (hα2 : α < 2) (hx : 0 ≤ x) :
    caputoDerivPaper α (fun t ↦ t ^ k) x =
      (k.factorial : ℝ) / Real.Gamma ((k : ℝ) + 1 - α) * x ^ ((k : ℝ) - α) := by
  rw [caputoDerivPaper_eq_caputoDerivOrder (n := 2) (by decide) (by norm_num; exact hα1)
    (by norm_num; exact hα2)]
  have heq : (fun t : ℝ ↦ t ^ k) = fun t : ℝ ↦ (t - 0) ^ k := by
    ext t; rw [sub_zero]
  rw [heq, caputoDerivOrder_sub_pow_of_le hk (by norm_num; exact hα2) hx, sub_zero]

private lemma rpow_mul_rpow_of_nonneg {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) :
    x ^ a * x ^ b = x ^ (a + b) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.zero_rpow ha.ne', Real.zero_rpow hb.ne', Real.zero_rpow (add_pos ha hb).ne']
  · exact (Real.rpow_add hpos a b).symm

private lemma gamma_five_halves :
    Real.Gamma (5 / 2 : ℝ) = 3 / 4 * Real.sqrt Real.pi := by
  rw [show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0),
    show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  ring

private lemma gamma_twentyseven_tenths :
    Real.Gamma (27 / 10 : ℝ) = 119 / 100 * Real.Gamma (7 / 10) := by
  rw [show (27 / 10 : ℝ) = (17 / 10 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (17 / 10 : ℝ) ≠ 0),
    show (17 / 10 : ℝ) = (7 / 10 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (7 / 10 : ℝ) ≠ 0)]
  ring

private lemma gamma_twentythree_tenths :
    Real.Gamma (23 / 10 : ℝ) = 39 / 100 * Real.Gamma (3 / 10) := by
  rw [show (23 / 10 : ℝ) = (13 / 10 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (13 / 10 : ℝ) ≠ 0),
    show (13 / 10 : ℝ) = (3 / 10 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (3 / 10 : ℝ) ≠ 0)]
  ring

private lemma gamma_twentyone_tenths :
    Real.Gamma (21 / 10 : ℝ) = 11 / 100 * Real.Gamma (1 / 10) := by
  rw [show (21 / 10 : ℝ) = (11 / 10 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (11 / 10 : ℝ) ≠ 0),
    show (11 / 10 : ℝ) = (1 / 10 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 10 : ℝ) ≠ 0)]
  ring

private lemma gamma_thirtyseven_tenths :
    Real.Gamma (37 / 10 : ℝ) = 3213 / 1000 * Real.Gamma (7 / 10) := by
  rw [show (37 / 10 : ℝ) = (27 / 10 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (27 / 10 : ℝ) ≠ 0), gamma_twentyseven_tenths]
  ring

/-! ### Section 5: Linear Fractional Differential Equations and Exact Power Solutions -/

/-- Pointwise solution predicate on $s \subseteq \mathbb{R}$ for Equation (12):
$$K(x)\, D^{1/2} u(x) - u(x) + x^\beta - K(x)\, D^{1/2}(x^\beta) = 0.$$ -/
def isEq5_0SolutionOn (K : ℝ → ℝ) (β : ℝ) (u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsQuasilinearCaputoSolutionOn (fun _ : Unit ↦ (1 / 2 : ℝ)) (fun _ _ x ↦ K x)
    (fun x ↦ x ^ β - K x * caputoDerivPaper (1 / 2) (fun t ↦ t ^ β) x) id u s

/-- Definitional unfolding of `Papers.arxiv_2112_09258.isEq5_0SolutionOn`. -/
lemma isEq5_0SolutionOn_def (K : ℝ → ℝ) (β : ℝ) (u : ℝ → ℝ) (s : Set ℝ) :
    isEq5_0SolutionOn K β u s =
      IsQuasilinearCaputoSolutionOn (fun _ : Unit ↦ (1 / 2 : ℝ)) (fun _ _ x ↦ K x)
        (fun x ↦ x ^ β - K x * caputoDerivPaper (1 / 2) (fun t ↦ t ^ β) x) id u s := rfl

/-- Pointwise algebraic form of `Papers.arxiv_2112_09258.isEq5_0SolutionOn`. -/
@[simp, grind =] theorem isEq5_0SolutionOn_iff (K : ℝ → ℝ) (β : ℝ) (u : ℝ → ℝ) (s : Set ℝ) :
    isEq5_0SolutionOn K β u s ↔
      ∀ x ∈ s, K x * caputoDerivPaper (1 / 2) u x - u x + x ^ β -
        K x * caputoDerivPaper (1 / 2) (fun t ↦ t ^ β) x = 0 := by
  rw [isEq5_0SolutionOn_def, isQuasilinearCaputoSolutionOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [quasilinearCaputoLHS_def, Finset.univ_unique, Finset.sum_singleton, id_eq]
  constructor <;> intro h <;> linarith

/-- Exact power solution for Equation (12): for any coefficient function $K : \mathbb{R} \to
\mathbb{R}$, exponent $\beta \in \mathbb{R}$, and domain $s \subseteq \mathbb{R}$,
$u(x) = x^\beta$ satisfies `isEq5_0SolutionOn K β u s`. -/
theorem isSolution_eq5_0 (K : ℝ → ℝ) (β : ℝ) (s : Set ℝ) :
    isEq5_0SolutionOn K β (fun t ↦ t ^ β) s := by
  rw [isEq5_0SolutionOn_iff]
  intro x _
  ring

/-- Pointwise solution predicate on $s \subseteq \mathbb{R}$ for Equation (13):
$$D^{1/2} u(x) - u(x) + x^{6/5} - \frac{6}{5}\mathcal{B}(1/2, 6/5)\frac{x^{7/10}}{\sqrt{\pi}}
= 0.$$ -/
def isEq5_1aSolutionOn (u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsQuasilinearCaputoSolutionOn (fun _ : Unit ↦ (1 / 2 : ℝ)) (fun _ _ _ ↦ (1 : ℝ))
    (fun x ↦ x ^ (6 / 5 : ℝ) -
      (6 / 5 : ℝ) * ProbabilityTheory.beta (1 / 2) (6 / 5) *
        (x ^ (7 / 10 : ℝ) / Real.sqrt Real.pi))
    id u s

/-- Definitional unfolding of `Papers.arxiv_2112_09258.isEq5_1aSolutionOn`. -/
lemma isEq5_1aSolutionOn_def (u : ℝ → ℝ) (s : Set ℝ) :
    isEq5_1aSolutionOn u s =
      IsQuasilinearCaputoSolutionOn (fun _ : Unit ↦ (1 / 2 : ℝ)) (fun _ _ _ ↦ (1 : ℝ))
        (fun x ↦ x ^ (6 / 5 : ℝ) -
          (6 / 5 : ℝ) * ProbabilityTheory.beta (1 / 2) (6 / 5) *
            (x ^ (7 / 10 : ℝ) / Real.sqrt Real.pi))
        id u s := rfl

/-- Pointwise algebraic form of `Papers.arxiv_2112_09258.isEq5_1aSolutionOn`. -/
@[simp, grind =] theorem isEq5_1aSolutionOn_iff (u : ℝ → ℝ) (s : Set ℝ) :
    isEq5_1aSolutionOn u s ↔
      ∀ x ∈ s, caputoDerivPaper (1 / 2) u x - u x + x ^ (6 / 5 : ℝ) -
        (6 / 5 : ℝ) * ProbabilityTheory.beta (1 / 2) (6 / 5) *
          (x ^ (7 / 10 : ℝ) / Real.sqrt Real.pi) = 0 := by
  rw [isEq5_1aSolutionOn_def, isQuasilinearCaputoSolutionOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [quasilinearCaputoLHS_def, Finset.univ_unique, Finset.sum_singleton, one_mul, id_eq]
  constructor <;> intro h <;> linarith

/-- Beta-to-Gamma coefficient identity for Equation (13):
$$\frac{6}{5}\frac{\mathcal{B}(1/2, 6/5)}{\sqrt{\pi}} = \frac{\Gamma(11/5)}{\Gamma(17/10)}.$$ -/
theorem beta_half_six_fifths_identity :
    (6 / 5 : ℝ) * ProbabilityTheory.beta (1 / 2) (6 / 5) / Real.sqrt Real.pi =
      Real.Gamma (11 / 5) / Real.Gamma (17 / 10) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq,
    show (1 / 2 : ℝ) + 6 / 5 = 17 / 10 by norm_num,
    show (11 / 5 : ℝ) = (6 / 5 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (6 / 5 : ℝ) ≠ 0)]
  field_simp [hpi]

/-- Exact solution for Equation (13): $u(x) = x^{6/5}$ satisfies `isEq5_1aSolutionOn` on
$[0, \infty)$. -/
theorem isSolution_eq5_1a :
    isEq5_1aSolutionOn (fun x ↦ x ^ (6 / 5 : ℝ)) (Ici 0) := by
  rw [isEq5_1aSolutionOn_iff]
  intro x hx
  have hcap := caputoDerivPaper_rpow_of_lt_one (1 / 2) (6 / 5)
    (by norm_num) (by norm_num) (by norm_num) hx
  rw [show (6 / 5 : ℝ) + 1 = 11 / 5 by norm_num,
    show (11 / 5 : ℝ) - 1 / 2 = 17 / 10 by norm_num,
    show (6 / 5 : ℝ) - 1 / 2 = 7 / 10 by norm_num] at hcap
  have hcoeff : (6 / 5 : ℝ) * ProbabilityTheory.beta (1 / 2) (6 / 5) *
      (x ^ (7 / 10 : ℝ) / Real.sqrt Real.pi) =
      Real.Gamma (11 / 5) / Real.Gamma (17 / 10) * x ^ (7 / 10 : ℝ) := by
    calc (6 / 5 : ℝ) * ProbabilityTheory.beta (1 / 2) (6 / 5) *
          (x ^ (7 / 10 : ℝ) / Real.sqrt Real.pi)
        = ((6 / 5 : ℝ) * ProbabilityTheory.beta (1 / 2) (6 / 5) / Real.sqrt Real.pi) *
            x ^ (7 / 10 : ℝ) := by ring
      _ = Real.Gamma (11 / 5) / Real.Gamma (17 / 10) * x ^ (7 / 10 : ℝ) := by
          rw [beta_half_six_fifths_identity]
  rw [hcap, hcoeff]
  ring

/-- Pointwise solution predicate on $s \subseteq \mathbb{R}$ for Equation (14):
$$D^{1/2} u(x) - u(x) + x^{1/2} - \frac{\sqrt{\pi}}{2} = 0.$$ -/
def isEq5_1bSolutionOn (u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsQuasilinearCaputoSolutionOn (fun _ : Unit ↦ (1 / 2 : ℝ)) (fun _ _ _ ↦ (1 : ℝ))
    (fun x ↦ x ^ (1 / 2 : ℝ) - Real.sqrt Real.pi / 2) id u s

/-- Definitional unfolding of `Papers.arxiv_2112_09258.isEq5_1bSolutionOn`. -/
lemma isEq5_1bSolutionOn_def (u : ℝ → ℝ) (s : Set ℝ) :
    isEq5_1bSolutionOn u s =
      IsQuasilinearCaputoSolutionOn (fun _ : Unit ↦ (1 / 2 : ℝ)) (fun _ _ _ ↦ (1 : ℝ))
        (fun x ↦ x ^ (1 / 2 : ℝ) - Real.sqrt Real.pi / 2) id u s := rfl

/-- Pointwise algebraic form of `Papers.arxiv_2112_09258.isEq5_1bSolutionOn`. -/
@[simp, grind =] theorem isEq5_1bSolutionOn_iff (u : ℝ → ℝ) (s : Set ℝ) :
    isEq5_1bSolutionOn u s ↔
      ∀ x ∈ s, caputoDerivPaper (1 / 2) u x - u x + x ^ (1 / 2 : ℝ) -
        Real.sqrt Real.pi / 2 = 0 := by
  rw [isEq5_1bSolutionOn_def, isQuasilinearCaputoSolutionOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [quasilinearCaputoLHS_def, Finset.univ_unique, Finset.sum_singleton, one_mul, id_eq]
  constructor <;> intro h <;> linarith

/-- Exact interior solution for Equation (14): $u(x) = x^{1/2}$ satisfies `isEq5_1bSolutionOn` on
$(0, \infty)$. -/
theorem isSolution_eq5_1b :
    isEq5_1bSolutionOn (fun x ↦ x ^ (1 / 2 : ℝ)) (Ioi 0) := by
  rw [isEq5_1bSolutionOn_iff]
  intro x (hx : 0 < x)
  rw [caputoDerivPaper_eq_caputoDerivOrder le_rfl (by norm_num) (by norm_num)]
  have heq : (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) = fun t : ℝ ↦ (t - 0) ^ (1 / 2 : ℝ) := by
    ext t; rw [sub_zero]
  rw [heq, caputoDerivOrder_sub_rpow (by norm_num) (by norm_num) hx, sub_zero,
    show (1 / 2 : ℝ) + 1 - 1 / 2 = 1 by norm_num, Real.Gamma_one, div_one,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
    sub_self, Real.rpow_zero]
  ring

/-- Endpoint failure for Equation (14): $u(x) = x^{1/2}$ does not satisfy Equation (14) on
$[0, \infty)$ because at $x = 0$ the left-hand side evaluates to $-\sqrt{\pi}/2 \ne 0$. -/
theorem not_isSolution_eq5_1b_at_zero :
    ¬ isEq5_1bSolutionOn (fun x ↦ x ^ (1 / 2 : ℝ)) (Ici 0) := by
  rw [isEq5_1bSolutionOn_iff]
  intro h
  have h0 := h 0 (mem_Ici.mpr le_rfl)
  rw [caputoDerivPaper_at_zero, Real.zero_rpow (by norm_num)] at h0
  have hpi : 0 < Real.sqrt Real.pi / 2 := half_pos (Real.sqrt_pos.mpr Real.pi_pos)
  linarith

/-- Pointwise solution predicate on $s \subseteq \mathbb{R}$ for Equation (15):
$$\left(\frac{1}{4} + x^2\right) D^{1/2} u(x) - u(x) + x -
  \frac{2}{\sqrt{\pi}}\left(\frac{1}{4}\sqrt{x} + x^{5/2}\right) = 0.$$ -/
def isEq5_2aSolutionOn (u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsQuasilinearCaputoSolutionOn (fun _ : Unit ↦ (1 / 2 : ℝ)) (fun _ _ x ↦ 1 / 4 + x ^ 2)
    (fun x ↦ x - 2 / Real.sqrt Real.pi * (1 / 4 * Real.sqrt x + x ^ (5 / 2 : ℝ))) id u s

/-- Definitional unfolding of `Papers.arxiv_2112_09258.isEq5_2aSolutionOn`. -/
lemma isEq5_2aSolutionOn_def (u : ℝ → ℝ) (s : Set ℝ) :
    isEq5_2aSolutionOn u s =
      IsQuasilinearCaputoSolutionOn (fun _ : Unit ↦ (1 / 2 : ℝ)) (fun _ _ x ↦ 1 / 4 + x ^ 2)
        (fun x ↦ x - 2 / Real.sqrt Real.pi * (1 / 4 * Real.sqrt x + x ^ (5 / 2 : ℝ)))
        id u s := rfl

/-- Pointwise algebraic form of `Papers.arxiv_2112_09258.isEq5_2aSolutionOn`. -/
@[simp, grind =] theorem isEq5_2aSolutionOn_iff (u : ℝ → ℝ) (s : Set ℝ) :
    isEq5_2aSolutionOn u s ↔
      ∀ x ∈ s, (1 / 4 + x ^ 2) * caputoDerivPaper (1 / 2) u x - u x + x -
        2 / Real.sqrt Real.pi * (1 / 4 * Real.sqrt x + x ^ (5 / 2 : ℝ)) = 0 := by
  rw [isEq5_2aSolutionOn_def, isQuasilinearCaputoSolutionOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [quasilinearCaputoLHS_def, Finset.univ_unique, Finset.sum_singleton, id_eq]
  constructor <;> intro h <;> linarith

/-- Exact solution for Equation (15): $u(x) = x$ (`id`) satisfies `isEq5_2aSolutionOn` on
$[0, \infty)$. -/
theorem isSolution_eq5_2a :
    isEq5_2aSolutionOn id (Ici 0) := by
  rw [isEq5_2aSolutionOn_iff]
  intro x hx
  have hrpow : x ^ 2 * Real.sqrt x = x ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_natCast x 2, Real.sqrt_eq_rpow,
      rpow_mul_rpow_of_nonneg hx (by norm_num) (by norm_num)]
    norm_num
  rw [caputoDerivPaper_one_half_id hx, id_eq]
  calc (1 / 4 + x ^ 2) * (2 / Real.sqrt Real.pi * Real.sqrt x) - x + x -
        2 / Real.sqrt Real.pi * (1 / 4 * Real.sqrt x + x ^ (5 / 2 : ℝ))
      = 2 / Real.sqrt Real.pi * (x ^ 2 * Real.sqrt x - x ^ (5 / 2 : ℝ)) := by ring
    _ = 0 := by rw [hrpow, sub_self, mul_zero]

/-- Pointwise solution predicate on $s \subseteq \mathbb{R}$ for Equation (16):
$$\left(\frac{1}{100} + x^2\right) D^{1/2} u(x) - u(x) + x^2 -
  \frac{8}{3\sqrt{\pi}}\left(\frac{1}{100}x^{3/2} + x^{7/2}\right) = 0.$$ -/
def isEq5_2bSolutionOn (u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsQuasilinearCaputoSolutionOn (fun _ : Unit ↦ (1 / 2 : ℝ)) (fun _ _ x ↦ 1 / 100 + x ^ 2)
    (fun x ↦ x ^ 2 -
      8 / (3 * Real.sqrt Real.pi) * (1 / 100 * x ^ (3 / 2 : ℝ) + x ^ (7 / 2 : ℝ)))
    id u s

/-- Definitional unfolding of `Papers.arxiv_2112_09258.isEq5_2bSolutionOn`. -/
lemma isEq5_2bSolutionOn_def (u : ℝ → ℝ) (s : Set ℝ) :
    isEq5_2bSolutionOn u s =
      IsQuasilinearCaputoSolutionOn (fun _ : Unit ↦ (1 / 2 : ℝ)) (fun _ _ x ↦ 1 / 100 + x ^ 2)
        (fun x ↦ x ^ 2 -
          8 / (3 * Real.sqrt Real.pi) * (1 / 100 * x ^ (3 / 2 : ℝ) + x ^ (7 / 2 : ℝ)))
        id u s := rfl

/-- Pointwise algebraic form of `Papers.arxiv_2112_09258.isEq5_2bSolutionOn`. -/
@[simp, grind =] theorem isEq5_2bSolutionOn_iff (u : ℝ → ℝ) (s : Set ℝ) :
    isEq5_2bSolutionOn u s ↔
      ∀ x ∈ s, (1 / 100 + x ^ 2) * caputoDerivPaper (1 / 2) u x - u x + x ^ 2 -
        8 / (3 * Real.sqrt Real.pi) * (1 / 100 * x ^ (3 / 2 : ℝ) + x ^ (7 / 2 : ℝ)) = 0 := by
  rw [isEq5_2bSolutionOn_def, isQuasilinearCaputoSolutionOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [quasilinearCaputoLHS_def, Finset.univ_unique, Finset.sum_singleton, id_eq]
  constructor <;> intro h <;> linarith

/-- Exact solution for Equation (16): $u(x) = x^2$ satisfies `isEq5_2bSolutionOn` on
$[0, \infty)$. -/
theorem isSolution_eq5_2b :
    isEq5_2bSolutionOn (fun x ↦ x ^ 2) (Ici 0) := by
  rw [isEq5_2bSolutionOn_iff]
  intro x hx
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hcap : caputoDerivPaper (1 / 2) (fun t ↦ t ^ 2) x =
      8 / (3 * Real.sqrt Real.pi) * x ^ (3 / 2 : ℝ) := by
    rw [caputoDerivPaper_pow_of_lt_one (1 / 2) 2 (by decide) (by norm_num) (by norm_num) hx,
      Nat.factorial_two, Nat.cast_ofNat,
      show (2 : ℝ) + 1 - 1 / 2 = 5 / 2 by norm_num,
      show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num, gamma_five_halves]
    congr 1
    field_simp [hpi]
    norm_num
  have hrpow : x ^ 2 * x ^ (3 / 2 : ℝ) = x ^ (7 / 2 : ℝ) := by
    rw [← Real.rpow_natCast x 2, rpow_mul_rpow_of_nonneg hx (by norm_num) (by norm_num)]
    norm_num
  rw [hcap]
  calc (1 / 100 + x ^ 2) * (8 / (3 * Real.sqrt Real.pi) * x ^ (3 / 2 : ℝ)) - x ^ 2 + x ^ 2 -
        8 / (3 * Real.sqrt Real.pi) * (1 / 100 * x ^ (3 / 2 : ℝ) + x ^ (7 / 2 : ℝ))
      = 8 / (3 * Real.sqrt Real.pi) * (x ^ 2 * x ^ (3 / 2 : ℝ) - x ^ (7 / 2 : ℝ)) := by ring
    _ = 0 := by rw [hrpow, sub_self, mul_zero]

/-! ### Section 6: Quasilinear and Semilinear Equations and Exact Solutions -/

/-- Solution predicate on $s \subseteq \mathbb{R}$ for Section 6 Example 1 (`\label{Example1}`,
Equation (19)):
$$D^{3/10} u(x) + x\, D^{7/10} u(x) + \cos(u(x))\, D^{9/10} u(x) + \sin(x)
  = u(x)^2 + \tan(u(x))$$
subject to the initial condition $u(0) = 0$. -/
def isExample6_1SolutionOn (u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  u 0 = 0 ∧
    IsQuasilinearCaputoSolutionOn ![3 / 10, 7 / 10, 9 / 10]
      ![fun _ _ ↦ 1, fun _ x ↦ x, fun ux _ ↦ Real.cos ux]
      Real.sin (fun y ↦ y ^ 2 + Real.tan y) u s

/-- Definitional unfolding of `Papers.arxiv_2112_09258.isExample6_1SolutionOn`. -/
lemma isExample6_1SolutionOn_def (u : ℝ → ℝ) (s : Set ℝ) :
    isExample6_1SolutionOn u s =
      (u 0 = 0 ∧
        IsQuasilinearCaputoSolutionOn ![3 / 10, 7 / 10, 9 / 10]
          ![fun _ _ ↦ 1, fun _ x ↦ x, fun ux _ ↦ Real.cos ux]
          Real.sin (fun y ↦ y ^ 2 + Real.tan y) u s) := rfl

/-- Expanded pointwise form of `Papers.arxiv_2112_09258.isExample6_1SolutionOn`. -/
@[simp, grind =] theorem isExample6_1SolutionOn_iff (u : ℝ → ℝ) (s : Set ℝ) :
    isExample6_1SolutionOn u s ↔
      u 0 = 0 ∧ ∀ x ∈ s,
        caputoDerivPaper (3 / 10) u x + x * caputoDerivPaper (7 / 10) u x +
          Real.cos (u x) * caputoDerivPaper (9 / 10) u x + Real.sin x =
            u x ^ 2 + Real.tan (u x) := by
  rw [isExample6_1SolutionOn_def, isQuasilinearCaputoSolutionOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [quasilinearCaputoLHS_def, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one_mul]
  dsimp only [Matrix.vecHead, Matrix.vecTail]
  simp only [Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- Solution predicate on $s \subseteq \mathbb{R}$ for Modified Example 1 (`\label{Example1a}`,
Equation (20)):
$$D^{3/10} u(x) + x\, D^{7/10} u(x) + \cos(u(x))\, D^{9/10} u(x) + x^4 - \tan(x^2) +
  \frac{200}{119\Gamma(7/10)} x^{17/10} + \frac{200}{39\Gamma(3/10)} x^{23/10} +
  \cos(x^2)\frac{200}{11\Gamma(1/10)} x^{11/10} = u(x)^2 + \tan(u(x))$$
subject to the initial condition $u(0) = 0$. -/
def isExample6_1aSolutionOn (u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  u 0 = 0 ∧
    IsQuasilinearCaputoSolutionOn ![3 / 10, 7 / 10, 9 / 10]
      ![fun _ _ ↦ 1, fun _ x ↦ x, fun ux _ ↦ Real.cos ux]
      (fun x ↦ x ^ 4 - Real.tan (x ^ 2) +
        200 / (119 * Real.Gamma (7 / 10)) * x ^ (17 / 10 : ℝ) +
        200 / (39 * Real.Gamma (3 / 10)) * x ^ (23 / 10 : ℝ) +
        Real.cos (x ^ 2) * (200 / (11 * Real.Gamma (1 / 10)) * x ^ (11 / 10 : ℝ)))
      (fun y ↦ y ^ 2 + Real.tan y) u s

/-- Definitional unfolding of `Papers.arxiv_2112_09258.isExample6_1aSolutionOn`. -/
lemma isExample6_1aSolutionOn_def (u : ℝ → ℝ) (s : Set ℝ) :
    isExample6_1aSolutionOn u s =
      (u 0 = 0 ∧
        IsQuasilinearCaputoSolutionOn ![3 / 10, 7 / 10, 9 / 10]
          ![fun _ _ ↦ 1, fun _ x ↦ x, fun ux _ ↦ Real.cos ux]
          (fun x ↦ x ^ 4 - Real.tan (x ^ 2) +
            200 / (119 * Real.Gamma (7 / 10)) * x ^ (17 / 10 : ℝ) +
            200 / (39 * Real.Gamma (3 / 10)) * x ^ (23 / 10 : ℝ) +
            Real.cos (x ^ 2) * (200 / (11 * Real.Gamma (1 / 10)) * x ^ (11 / 10 : ℝ)))
          (fun y ↦ y ^ 2 + Real.tan y) u s) := rfl

/-- Expanded pointwise form of `Papers.arxiv_2112_09258.isExample6_1aSolutionOn`. -/
@[simp, grind =] theorem isExample6_1aSolutionOn_iff (u : ℝ → ℝ) (s : Set ℝ) :
    isExample6_1aSolutionOn u s ↔
      u 0 = 0 ∧ ∀ x ∈ s,
        caputoDerivPaper (3 / 10) u x + x * caputoDerivPaper (7 / 10) u x +
          Real.cos (u x) * caputoDerivPaper (9 / 10) u x + x ^ 4 - Real.tan (x ^ 2) +
          200 / (119 * Real.Gamma (7 / 10)) * x ^ (17 / 10 : ℝ) +
          200 / (39 * Real.Gamma (3 / 10)) * x ^ (23 / 10 : ℝ) +
          Real.cos (x ^ 2) * (200 / (11 * Real.Gamma (1 / 10)) * x ^ (11 / 10 : ℝ)) =
            u x ^ 2 + Real.tan (u x) := by
  rw [isExample6_1aSolutionOn_def, isQuasilinearCaputoSolutionOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [quasilinearCaputoLHS_def, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one_mul]
  dsimp only [Matrix.vecHead, Matrix.vecTail]
  simp only [Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero]
  constructor <;> intro h <;> linarith

/-- Exact solution for Modified Example 1: $u(x) = -x^2$ satisfies
`isExample6_1aSolutionOn` on $[0, \infty)$. -/
theorem isSolution_example6_1a :
    isExample6_1aSolutionOn (fun x ↦ -x ^ 2) (Ici 0) := by
  rw [isExample6_1aSolutionOn_iff]
  refine ⟨by norm_num, fun x hx ↦ ?_⟩
  have hneg : (fun t : ℝ ↦ -t ^ 2) = -(fun t : ℝ ↦ t ^ 2) := rfl
  have hG7 : Real.Gamma (7 / 10 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG3 : Real.Gamma (3 / 10 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG1 : Real.Gamma (1 / 10 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hD03 : caputoDerivPaper (3 / 10) (fun t ↦ -t ^ 2) x =
      -(200 / (119 * Real.Gamma (7 / 10)) * x ^ (17 / 10 : ℝ)) := by
    rw [hneg, caputoDerivPaper_neg,
      caputoDerivPaper_pow_of_lt_one (3 / 10) 2 (by decide) (by norm_num) (by norm_num) hx,
      Nat.factorial_two, Nat.cast_ofNat,
      show (2 : ℝ) + 1 - 3 / 10 = 27 / 10 by norm_num,
      show (2 : ℝ) - 3 / 10 = 17 / 10 by norm_num, gamma_twentyseven_tenths]
    congr 1
    field_simp [hG7]
    ring
  have hD07 : caputoDerivPaper (7 / 10) (fun t ↦ -t ^ 2) x =
      -(200 / (39 * Real.Gamma (3 / 10)) * x ^ (13 / 10 : ℝ)) := by
    rw [hneg, caputoDerivPaper_neg,
      caputoDerivPaper_pow_of_lt_one (7 / 10) 2 (by decide) (by norm_num) (by norm_num) hx,
      Nat.factorial_two, Nat.cast_ofNat,
      show (2 : ℝ) + 1 - 7 / 10 = 23 / 10 by norm_num,
      show (2 : ℝ) - 7 / 10 = 13 / 10 by norm_num, gamma_twentythree_tenths]
    congr 1
    field_simp [hG3]
    ring
  have hD09 : caputoDerivPaper (9 / 10) (fun t ↦ -t ^ 2) x =
      -(200 / (11 * Real.Gamma (1 / 10)) * x ^ (11 / 10 : ℝ)) := by
    rw [hneg, caputoDerivPaper_neg,
      caputoDerivPaper_pow_of_lt_one (9 / 10) 2 (by decide) (by norm_num) (by norm_num) hx,
      Nat.factorial_two, Nat.cast_ofNat,
      show (2 : ℝ) + 1 - 9 / 10 = 21 / 10 by norm_num,
      show (2 : ℝ) - 9 / 10 = 11 / 10 by norm_num, gamma_twentyone_tenths]
    congr 1
    field_simp [hG1]
    ring
  have hrpow23 : x * x ^ (13 / 10 : ℝ) = x ^ (23 / 10 : ℝ) := by
    calc x * x ^ (13 / 10 : ℝ)
        = x ^ (1 : ℝ) * x ^ (13 / 10 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) + 13 / 10) := rpow_mul_rpow_of_nonneg hx zero_lt_one (by norm_num)
      _ = x ^ (23 / 10 : ℝ) := by norm_num
  rw [hD03, hD07, hD09, Real.cos_neg, Real.tan_neg]
  calc -(200 / (119 * Real.Gamma (7 / 10)) * x ^ (17 / 10 : ℝ)) +
        x * -(200 / (39 * Real.Gamma (3 / 10)) * x ^ (13 / 10 : ℝ)) +
        Real.cos (x ^ 2) * -(200 / (11 * Real.Gamma (1 / 10)) * x ^ (11 / 10 : ℝ)) +
        x ^ 4 - Real.tan (x ^ 2) +
        200 / (119 * Real.Gamma (7 / 10)) * x ^ (17 / 10 : ℝ) +
        200 / (39 * Real.Gamma (3 / 10)) * x ^ (23 / 10 : ℝ) +
        Real.cos (x ^ 2) * (200 / (11 * Real.Gamma (1 / 10)) * x ^ (11 / 10 : ℝ))
      = (-x ^ 2) ^ 2 + -Real.tan (x ^ 2) +
          200 / (39 * Real.Gamma (3 / 10)) * (x ^ (23 / 10 : ℝ) - x * x ^ (13 / 10 : ℝ)) := by
        ring
    _ = (-x ^ 2) ^ 2 + -Real.tan (x ^ 2) := by rw [hrpow23, sub_self, mul_zero, add_zero]

/-- Solution predicate on $s \subseteq \mathbb{R}$ for Equation (21):
$$x\, u(x)\, D^{13/10} u(x) + e^x\, D^{17/10} u(x) - 40 x^4 = \sin(u(x))$$
subject to the initial conditions $u(0) = 0$ and $u'(0) = 0$. -/
def isExample6_2SolutionOn (u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  u 0 = 0 ∧ deriv u 0 = 0 ∧
    IsQuasilinearCaputoSolutionOn ![13 / 10, 17 / 10]
      ![fun ux x ↦ x * ux, fun _ x ↦ Real.exp x]
      (fun x ↦ -40 * x ^ 4) Real.sin u s

/-- Definitional unfolding of `Papers.arxiv_2112_09258.isExample6_2SolutionOn`. -/
lemma isExample6_2SolutionOn_def (u : ℝ → ℝ) (s : Set ℝ) :
    isExample6_2SolutionOn u s =
      (u 0 = 0 ∧ deriv u 0 = 0 ∧
        IsQuasilinearCaputoSolutionOn ![13 / 10, 17 / 10]
          ![fun ux x ↦ x * ux, fun _ x ↦ Real.exp x]
          (fun x ↦ -40 * x ^ 4) Real.sin u s) := rfl

/-- Expanded pointwise form of `Papers.arxiv_2112_09258.isExample6_2SolutionOn`. -/
@[simp, grind =] theorem isExample6_2SolutionOn_iff (u : ℝ → ℝ) (s : Set ℝ) :
    isExample6_2SolutionOn u s ↔
      u 0 = 0 ∧ deriv u 0 = 0 ∧ ∀ x ∈ s,
        x * u x * caputoDerivPaper (13 / 10) u x +
          Real.exp x * caputoDerivPaper (17 / 10) u x - 40 * x ^ 4 = Real.sin (u x) := by
  rw [isExample6_2SolutionOn_def, isQuasilinearCaputoSolutionOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [quasilinearCaputoLHS_def, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linarith

/-- Solution predicate on $s \subseteq \mathbb{R}$ for Section 6 Example 2 (`\label{Example3bad}`,
Equation (22)):
$$x\, D^{17/10} u(x) + x^2\, D^{3/10} u(x) - 3x = 5 u(x) + \tan(u(x)).$$ -/
def isExample6_3badSolutionOn (u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsQuasilinearCaputoSolutionOn ![17 / 10, 3 / 10]
    ![fun _ x ↦ x, fun _ x ↦ x ^ 2]
    (fun x ↦ -3 * x) (fun y ↦ 5 * y + Real.tan y) u s

/-- Definitional unfolding of `Papers.arxiv_2112_09258.isExample6_3badSolutionOn`. -/
lemma isExample6_3badSolutionOn_def (u : ℝ → ℝ) (s : Set ℝ) :
    isExample6_3badSolutionOn u s =
      IsQuasilinearCaputoSolutionOn ![17 / 10, 3 / 10]
        ![fun _ x ↦ x, fun _ x ↦ x ^ 2]
        (fun x ↦ -3 * x) (fun y ↦ 5 * y + Real.tan y) u s := rfl

/-- Expanded pointwise form of `Papers.arxiv_2112_09258.isExample6_3badSolutionOn`. -/
@[simp, grind =] theorem isExample6_3badSolutionOn_iff (u : ℝ → ℝ) (s : Set ℝ) :
    isExample6_3badSolutionOn u s ↔
      ∀ x ∈ s, x * caputoDerivPaper (17 / 10) u x + x ^ 2 * caputoDerivPaper (3 / 10) u x -
        3 * x = 5 * u x + Real.tan (u x) := by
  rw [isExample6_3badSolutionOn_def, isQuasilinearCaputoSolutionOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [quasilinearCaputoLHS_def, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linarith

/-- Solution predicate on $s \subseteq \mathbb{R}$ for Modified Example 2 (`\label{Example3}`,
Equation (23)):
$$x\, D^{17/10} u(x) + x^2\, D^{3/10} u(x) + 3x^3 + \tan(x^4) = 5 u(x) + \tan(u(x)).$$ -/
def isExample6_3SolutionOn (u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsQuasilinearCaputoSolutionOn ![17 / 10, 3 / 10]
    ![fun _ x ↦ x, fun _ x ↦ x ^ 2]
    (fun x ↦ 3 * x ^ 3 + Real.tan (x ^ 4)) (fun y ↦ 5 * y + Real.tan y) u s

/-- Definitional unfolding of `Papers.arxiv_2112_09258.isExample6_3SolutionOn`. -/
lemma isExample6_3SolutionOn_def (u : ℝ → ℝ) (s : Set ℝ) :
    isExample6_3SolutionOn u s =
      IsQuasilinearCaputoSolutionOn ![17 / 10, 3 / 10]
        ![fun _ x ↦ x, fun _ x ↦ x ^ 2]
        (fun x ↦ 3 * x ^ 3 + Real.tan (x ^ 4)) (fun y ↦ 5 * y + Real.tan y) u s := rfl

/-- Expanded pointwise form of `Papers.arxiv_2112_09258.isExample6_3SolutionOn`. -/
@[simp, grind =] theorem isExample6_3SolutionOn_iff (u : ℝ → ℝ) (s : Set ℝ) :
    isExample6_3SolutionOn u s ↔
      ∀ x ∈ s, x * caputoDerivPaper (17 / 10) u x + x ^ 2 * caputoDerivPaper (3 / 10) u x +
        3 * x ^ 3 + Real.tan (x ^ 4) = 5 * u x + Real.tan (u x) := by
  rw [isExample6_3SolutionOn_def, isQuasilinearCaputoSolutionOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [quasilinearCaputoLHS_def, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linarith

/-- Solution predicate on $s \subseteq \mathbb{R}$ for Equation (24):
$$x\, D^{17/10} u(x) + x^2\, D^{3/10} u(x) + 5x^3 + \tan(x^3) -
  \frac{2000 x^{47/10}}{1071\Gamma(7/10)} - \frac{200 x^{23/10}}{13\Gamma(3/10)} =
  5 u(x) + \tan(u(x)).$$ -/
def isExample6_3chkSolutionOn (u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsQuasilinearCaputoSolutionOn ![17 / 10, 3 / 10]
    ![fun _ x ↦ x, fun _ x ↦ x ^ 2]
    (fun x ↦ 5 * x ^ 3 + Real.tan (x ^ 3) -
      2000 * x ^ (47 / 10 : ℝ) / (1071 * Real.Gamma (7 / 10)) -
      200 * x ^ (23 / 10 : ℝ) / (13 * Real.Gamma (3 / 10)))
    (fun y ↦ 5 * y + Real.tan y) u s

/-- Definitional unfolding of `Papers.arxiv_2112_09258.isExample6_3chkSolutionOn`. -/
lemma isExample6_3chkSolutionOn_def (u : ℝ → ℝ) (s : Set ℝ) :
    isExample6_3chkSolutionOn u s =
      IsQuasilinearCaputoSolutionOn ![17 / 10, 3 / 10]
        ![fun _ x ↦ x, fun _ x ↦ x ^ 2]
        (fun x ↦ 5 * x ^ 3 + Real.tan (x ^ 3) -
          2000 * x ^ (47 / 10 : ℝ) / (1071 * Real.Gamma (7 / 10)) -
          200 * x ^ (23 / 10 : ℝ) / (13 * Real.Gamma (3 / 10)))
        (fun y ↦ 5 * y + Real.tan y) u s := rfl

/-- Expanded pointwise form of `Papers.arxiv_2112_09258.isExample6_3chkSolutionOn`. -/
@[simp, grind =] theorem isExample6_3chkSolutionOn_iff (u : ℝ → ℝ) (s : Set ℝ) :
    isExample6_3chkSolutionOn u s ↔
      ∀ x ∈ s, x * caputoDerivPaper (17 / 10) u x + x ^ 2 * caputoDerivPaper (3 / 10) u x +
        5 * x ^ 3 + Real.tan (x ^ 3) -
        2000 * x ^ (47 / 10 : ℝ) / (1071 * Real.Gamma (7 / 10)) -
        200 * x ^ (23 / 10 : ℝ) / (13 * Real.Gamma (3 / 10)) =
          5 * u x + Real.tan (u x) := by
  rw [isExample6_3chkSolutionOn_def, isQuasilinearCaputoSolutionOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [quasilinearCaputoLHS_def, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linarith

/-- Exact solution for Equation (24): $u(x) = x^3$ satisfies
`isExample6_3chkSolutionOn` on $[0, \infty)$. -/
theorem isSolution_example6_3chk :
    isExample6_3chkSolutionOn (fun x ↦ x ^ 3) (Ici 0) := by
  rw [isExample6_3chkSolutionOn_iff]
  intro x hx
  have hG7 : Real.Gamma (7 / 10 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG3 : Real.Gamma (3 / 10 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hD17 : caputoDerivPaper (17 / 10) (fun t ↦ t ^ 3) x =
      200 / (13 * Real.Gamma (3 / 10)) * x ^ (13 / 10 : ℝ) := by
    rw [caputoDerivPaper_pow_of_one_le_lt_two (17 / 10) 3 (by decide)
        (by norm_num) (by norm_num) hx,
      show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat,
      show ((3 : ℕ) : ℝ) + 1 - 17 / 10 = 23 / 10 by norm_num,
      show ((3 : ℕ) : ℝ) - 17 / 10 = 13 / 10 by norm_num, gamma_twentythree_tenths]
    congr 1
    field_simp [hG3]
    norm_num
  have hD03 : caputoDerivPaper (3 / 10) (fun t ↦ t ^ 3) x =
      2000 / (1071 * Real.Gamma (7 / 10)) * x ^ (27 / 10 : ℝ) := by
    rw [caputoDerivPaper_pow_of_lt_one (3 / 10) 3 (by decide) (by norm_num) (by norm_num) hx,
      show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat,
      show ((3 : ℕ) : ℝ) + 1 - 3 / 10 = 37 / 10 by norm_num,
      show ((3 : ℕ) : ℝ) - 3 / 10 = 27 / 10 by norm_num, gamma_thirtyseven_tenths]
    congr 1
    field_simp [hG7]
    norm_num
  have hrpow23 : x * x ^ (13 / 10 : ℝ) = x ^ (23 / 10 : ℝ) := by
    calc x * x ^ (13 / 10 : ℝ)
        = x ^ (1 : ℝ) * x ^ (13 / 10 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) + 13 / 10) := rpow_mul_rpow_of_nonneg hx zero_lt_one (by norm_num)
      _ = x ^ (23 / 10 : ℝ) := by norm_num
  have hrpow47 : x ^ 2 * x ^ (27 / 10 : ℝ) = x ^ (47 / 10 : ℝ) := by
    rw [← Real.rpow_natCast x 2, rpow_mul_rpow_of_nonneg hx (by norm_num) (by norm_num)]
    norm_num
  rw [hD17, hD03]
  calc x * (200 / (13 * Real.Gamma (3 / 10)) * x ^ (13 / 10 : ℝ)) +
        x ^ 2 * (2000 / (1071 * Real.Gamma (7 / 10)) * x ^ (27 / 10 : ℝ)) +
        5 * x ^ 3 + Real.tan (x ^ 3) -
        2000 * x ^ (47 / 10 : ℝ) / (1071 * Real.Gamma (7 / 10)) -
        200 * x ^ (23 / 10 : ℝ) / (13 * Real.Gamma (3 / 10))
      = 5 * x ^ 3 + Real.tan (x ^ 3) +
          200 / (13 * Real.Gamma (3 / 10)) * (x * x ^ (13 / 10 : ℝ) - x ^ (23 / 10 : ℝ)) +
          2000 / (1071 * Real.Gamma (7 / 10)) *
            (x ^ 2 * x ^ (27 / 10 : ℝ) - x ^ (47 / 10 : ℝ)) := by ring
    _ = 5 * x ^ 3 + Real.tan (x ^ 3) := by
        rw [hrpow23, hrpow47, sub_self, sub_self, mul_zero, mul_zero, add_zero, add_zero]

end Papers.arxiv_2112_09258

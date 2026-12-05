module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Kryński, "The Schwarzian
   derivative and Euler--Lagrange equations", arXiv:2112.08712 (v1),
   https://arxiv.org/abs/2112.08712, DOI: https://doi.org/10.1016/j.geomphys.2022.104665.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.Schwarzian
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Generalized Wünschmann Invariants of the Fourth-Order Schwarzian Euler–Lagrange Equation

This module formalizes the 3-jet differential geometry and generalized Wünschmann invariants of
fourth-order ordinary differential equations $u'''' = F(t, u, u', u'', u''')$ for §2.3 of
Wojciech Kryński, *The Schwarzian derivative and Euler–Lagrange equations* (`arXiv:2112.08712v1`)
under standard Lean axioms.

Working on the canonical 3-jet space $J^3(\mathbb{R}, \mathbb{R}) = \mathbb{R}^5$ with coordinates
$(t, x, p, q, r)$, we define the 3-jet prolongation `jet3Prolong`, coordinate partial derivatives
via `deriv`, the total derivative vector field `totalDerivVec`, and the directional total
derivative operator `totalDeriv3`, proving the chain-rule identity along $C^4$ solutions of
$u'''' = F(j^3 u)$. We then formalize the Bryant / Dunajski–Tod generalized Wünschmann differential
invariants `wunschmannW1` and `wunschmannW0` for general $F$, prove that for the fourth-order
Euler–Lagrange right-hand side $F(p, q, r) = -3 q^3 / p^2 + 4 q r / p$ one has $W_1 = 0$ and
$W_0 = -\frac{36}{100} S(u)^2$ at every regular jet $p \ne 0$, deduce the simultaneous-vanishing
characterization $W_1 = W_0 = 0 \iff S(u) = 0$ together with a smooth non-vanishing witness
$u = \exp$, and establish smooth counterexamples refuting the typographical exponent $r^3$ in place
of $q^3$ on line 173 of `arXiv:2112.08712v1`.

## Main declarations

- `Jet3`, `jet3Prolong`,
  `jetSchwarzian`: 3-jet coordinate space $J^3(\mathbb{R}, \mathbb{R})$,
  3-jet prolongation $j^3 u(t) = (t, u(t), u'(t), u''(t), u'''(t))$, and jet-level Schwarzian
  functional agreeing definitionally with `Dynamics.schwarzian` along prolongations.
- `jetPartialT`, `jetPartialU`,
  `jetPartialP`, `jetPartialQ`,
  `jetPartialR`, `totalDerivVec`,
  `totalDeriv3`,
  `deriv_comp_jet3Prolong_eq_totalDeriv3`: coordinate partial derivatives on
  $J^3(\mathbb{R}, \mathbb{R})$, total derivative vector field and directional operator $X_F$, and
  chain-rule bridge along $C^4$ solutions of $u'''' = F(j^3 u)$.
- `wunschmannW1`, `wunschmannW0`: Bryant /
  Dunajski–Tod generalized Wünschmann invariants $W_1$ and $W_0$ of a fourth-order ODE
  $u'''' = F(t, u, u', u'', u''')$.
- `eulerLagrangeJetRHS`,
  `iteratedDeriv_four_eq_eulerLagrangeJetRHS_iff`,
  `jetPartialR_eulerLagrangeJetRHS`,
  `jetPartialQ_eulerLagrangeJetRHS`,
  `jetPartialP_eulerLagrangeJetRHS`,
  `wunschmannW1_eulerLagrangeJetRHS`,
  `wunschmannW0_eulerLagrangeJetRHS`,
  `wunschmann_both_eq_zero_iff_schwarzian_eq_zero`: fourth-order
  Euler–Lagrange right-hand side, its jet partial derivatives on $p \ne 0$, evaluation of $W_1 = 0$
  and $W_0 = -\frac{36}{100} S(u)^2$, characterization of simultaneous vanishing, and exponential
  non-vacuity witness (`wunschmannW0_prolong_exp_ne_zero`).
- `printedLine173JetRHS`,
  `inv_add_one_eulerLagrange_ne_printedLine173`,
  `printedLine173JetRHS_wunschmann_counterexample`: smooth counterexamples
  showing that the printed formula $-3 r^3 / p^2 + 4 q r / p$ on line 173 fails to match the
  Euler–Lagrange equation on $u(t) = (t + 1)^{-1}$ and violates both $W_1 = 0$ and
  $W_0 = -\frac{36}{100} S(u)^2$ on $u(t) = t + t^3 / 6$ at $t = 0$.

## Source correspondence

- §2.3, Equations `\eqref{eq_EL4a}` (`lines 168–186`) and proof setup (`line 210`):
  `Jet3`, `jet3Prolong`,
  `jetSchwarzian`, `jetPartialT`,
  `jetPartialU`, `jetPartialP`,
  `jetPartialQ`, `jetPartialR`,
  `totalDerivVec`, `totalDeriv3`,
  `deriv_comp_jet3Prolong_eq_totalDeriv3`,
  `wunschmannW1`, `wunschmannW0`,
  `eulerLagrangeJetRHS`,
  `iteratedDeriv_four_eq_eulerLagrangeJetRHS_iff`.
- §2.3, Theorem 2.4 (`lines 187–191, 208`) and Remark (`lines 76, 229`):
  `jetPartialR_eulerLagrangeJetRHS`,
  `jetPartialQ_eulerLagrangeJetRHS`,
  `jetPartialP_eulerLagrangeJetRHS`,
  `wunschmannW1_eulerLagrangeJetRHS`,
  `wunschmannW0_eulerLagrangeJetRHS`,
  `wunschmannW1_prolong_eulerLagrange`,
  `wunschmannW0_prolong_eulerLagrange`,
  `wunschmann_both_eq_zero_iff_schwarzian_eq_zero`,
  `wunschmannW0_prolong_exp`,
  `wunschmannW0_prolong_exp_ne_zero`.

## Formalization Notes

In `main.tex` (`arXiv:2112.08712v1`, §2.3):
- Line 173 prints $F(p, q, r) = -3 \frac{r^3}{p^2} + 4 \frac{q r}{p}$ (with $r^3$ in place of
  $q^3$; line 169 also writes $F(u', u'', u'')$ for $F(u', u'', u''')$). Multiplying Equation
  `\eqref{eq_EL4}` (`line 106`, $u'''' / u' = -3 (u'')^3 / (u')^3 + 4 u''' u'' / (u')^2$) by
  $u' = p$ yields $F(p, q, r) = -3 \frac{q^3}{p^2} + 4 \frac{q r}{p}$ (`eulerLagrangeJetRHS`).
  `inv_add_one_eulerLagrange_ne_printedLine173` and
  `printedLine173JetRHS_wunschmann_counterexample` verify on smooth regular curves that the printed
  exponent $r^3$ neither represents `\eqref{eq_EL4}` nor satisfies $W_1 = 0$ or
  $W_0 = -\frac{36}{100} S(u)^2$.
- Line 183 writes $F_3$ for $F_r$ in the term $\frac{7}{20} F_3 \frac{d^2}{dt^2} F_r$ of $W_0$
  (mixing numerical jet-index notation with coordinate-letter subscripts $p, q, r$).
-/

public section

open Filter Topology Set

namespace Papers.arxiv_2112_08712

section JetSpace

/-- The 3-jet space $J^3(\mathbb{R}, \mathbb{R}) = \mathbb{R}^5$ with standard coordinates
$(t, x, p, q, r) = (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2)$ representing $(t, u, u', u'',
u''')$. -/
abbrev Jet3 : Type := ℝ × ℝ × ℝ × ℝ × ℝ

/-- The 3-jet prolongation $j^3 u(t) = (t, u(t), u'(t), u''(t), u'''(t))$ of a function
$u : \mathbb{R} \to \mathbb{R}$ at $t \in \mathbb{R}$. -/
noncomputable def jet3Prolong (u : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (t, u t, deriv u t, iteratedDeriv 2 u t, iteratedDeriv 3 u t)

/-- Defining formula for `jet3Prolong`. -/
theorem jet3Prolong_def (u : ℝ → ℝ) (t : ℝ) :
    jet3Prolong u t = (t, u t, deriv u t, iteratedDeriv 2 u t, iteratedDeriv 3 u t) := by rfl

@[simp, grind =]
theorem jet3Prolong_fst (u : ℝ → ℝ) (t : ℝ) : (jet3Prolong u t).1 = t := by rfl

@[simp, grind =]
theorem jet3Prolong_u (u : ℝ → ℝ) (t : ℝ) : (jet3Prolong u t).2.1 = u t := by rfl

@[simp, grind =]
theorem jet3Prolong_p (u : ℝ → ℝ) (t : ℝ) : (jet3Prolong u t).2.2.1 = deriv u t := by rfl

@[simp, grind =]
theorem jet3Prolong_q (u : ℝ → ℝ) (t : ℝ) : (jet3Prolong u t).2.2.2.1 = iteratedDeriv 2 u t := by
  rfl

@[simp, grind =]
theorem jet3Prolong_r (u : ℝ → ℝ) (t : ℝ) : (jet3Prolong u t).2.2.2.2 = iteratedDeriv 3 u t := by
  rfl

/-- The Schwarzian expression $r / p - \frac{3}{2} (q / p)^2$ on the 3-jet space
$J^3(\mathbb{R}, \mathbb{R})$. -/
noncomputable def jetSchwarzian (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  z.2.2.2.2 / z.2.2.1 - (3 / 2 : ℝ) * (z.2.2.2.1 / z.2.2.1) ^ 2

/-- Defining formula for `jetSchwarzian`. -/
theorem jetSchwarzian_def (z : ℝ × ℝ × ℝ × ℝ × ℝ) :
    jetSchwarzian z = z.2.2.2.2 / z.2.2.1 - (3 / 2 : ℝ) * (z.2.2.2.1 / z.2.2.1) ^ 2 := by rfl

/-- Evaluating `jetSchwarzian` on the 3-jet prolongation of $u$ recovers `Dynamics.schwarzian u t`
everywhere on $\mathbb{R}$. -/
@[simp, grind =]
theorem jetSchwarzian_prolong (u : ℝ → ℝ) (t : ℝ) :
    jetSchwarzian (jet3Prolong u t) = Dynamics.schwarzian u t := by rfl

/-- Partial derivative $\partial_t G$ of $G : J^3(\mathbb{R}, \mathbb{R}) \to \mathbb{R}$ with
respect to the independent variable $t = z.1$. -/
noncomputable def jetPartialT (G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun τ ↦ G (τ, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2)) z.1

/-- Defining formula for `jetPartialT`. -/
theorem jetPartialT_def (G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) :
    jetPartialT G z = deriv (fun τ ↦ G (τ, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2)) z.1 := by rfl

/-- Partial derivative $\partial_u G$ of $G : J^3(\mathbb{R}, \mathbb{R}) \to \mathbb{R}$ with
respect to the dependent variable $x = z.2.1$. -/
noncomputable def jetPartialU (G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun τ ↦ G (z.1, τ, z.2.2.1, z.2.2.2.1, z.2.2.2.2)) z.2.1

/-- Defining formula for `jetPartialU`. -/
theorem jetPartialU_def (G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) :
    jetPartialU G z = deriv (fun τ ↦ G (z.1, τ, z.2.2.1, z.2.2.2.1, z.2.2.2.2)) z.2.1 := by rfl

/-- Partial derivative $\partial_p G$ of $G : J^3(\mathbb{R}, \mathbb{R}) \to \mathbb{R}$ with
respect to the first-derivative coordinate $p = z.2.2.1$. -/
noncomputable def jetPartialP (G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun τ ↦ G (z.1, z.2.1, τ, z.2.2.2.1, z.2.2.2.2)) z.2.2.1

/-- Defining formula for `jetPartialP`. -/
theorem jetPartialP_def (G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) :
    jetPartialP G z = deriv (fun τ ↦ G (z.1, z.2.1, τ, z.2.2.2.1, z.2.2.2.2)) z.2.2.1 := by rfl

/-- Partial derivative $\partial_q G$ of $G : J^3(\mathbb{R}, \mathbb{R}) \to \mathbb{R}$ with
respect to the second-derivative coordinate $q = z.2.2.2.1$. -/
noncomputable def jetPartialQ (G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun τ ↦ G (z.1, z.2.1, z.2.2.1, τ, z.2.2.2.2)) z.2.2.2.1

/-- Defining formula for `jetPartialQ`. -/
theorem jetPartialQ_def (G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) :
    jetPartialQ G z = deriv (fun τ ↦ G (z.1, z.2.1, z.2.2.1, τ, z.2.2.2.2)) z.2.2.2.1 := by rfl

/-- Partial derivative $\partial_r G$ of $G : J^3(\mathbb{R}, \mathbb{R}) \to \mathbb{R}$ with
respect to the third-derivative coordinate $r = z.2.2.2.2$. -/
noncomputable def jetPartialR (G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun τ ↦ G (z.1, z.2.1, z.2.2.1, z.2.2.2.1, τ)) z.2.2.2.2

/-- Defining formula for `jetPartialR`. -/
theorem jetPartialR_def (G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) :
    jetPartialR G z = deriv (fun τ ↦ G (z.1, z.2.1, z.2.2.1, z.2.2.2.1, τ)) z.2.2.2.2 := by rfl

/-- The Cartan total derivative vector field
$X_F(t, x, p, q, r) = (1, p, q, r, F(t, x, p, q, r))$ on $J^3(\mathbb{R}, \mathbb{R})$ associated
to a fourth-order ODE $u'''' = F(t, u, u', u'', u''')$. -/
def totalDerivVec (F : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ :=
  (1, z.2.2.1, z.2.2.2.1, z.2.2.2.2, F z)

/-- Defining formula for `totalDerivVec`. -/
theorem totalDerivVec_def (F : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) :
    totalDerivVec F z = (1, z.2.2.1, z.2.2.2.1, z.2.2.2.2, F z) := by rfl

/-- The total derivative operator
$X_F(G) = \partial_t G + p \partial_u G + q \partial_p G + r \partial_q G + F \partial_r G$ on
3-jet functions associated to $u'''' = F(t, u, u', u'', u''')$. -/
noncomputable def totalDeriv3 (F G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  jetPartialT G z + z.2.2.1 * jetPartialU G z + z.2.2.2.1 * jetPartialP G z +
    z.2.2.2.2 * jetPartialQ G z + F z * jetPartialR G z

/-- Defining formula for `totalDeriv3`. -/
theorem totalDeriv3_def (F G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) :
    totalDeriv3 F G z =
      jetPartialT G z + z.2.2.1 * jetPartialU G z + z.2.2.2.1 * jetPartialP G z +
        z.2.2.2.2 * jetPartialQ G z + F z * jetPartialR G z := by
  rfl

private lemma jetPartialT_eq_fderiv {G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {z : ℝ × ℝ × ℝ × ℝ × ℝ}
    (hG : DifferentiableAt ℝ G z) :
    jetPartialT G z = fderiv ℝ G z (1, 0, 0, 0, 0) := by
  have hγ : HasDerivAt (fun τ : ℝ ↦ (τ, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2))
      (1, 0, 0, 0, 0) z.1 :=
    (hasDerivAt_id z.1).prodMk <| (hasDerivAt_const z.1 z.2.1).prodMk <|
      (hasDerivAt_const z.1 z.2.2.1).prodMk <|
        (hasDerivAt_const z.1 z.2.2.2.1).prodMk (hasDerivAt_const z.1 z.2.2.2.2)
  exact (hG.hasFDerivAt.comp_hasDerivAt_of_eq z.1 hγ rfl).deriv

private lemma jetPartialU_eq_fderiv {G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {z : ℝ × ℝ × ℝ × ℝ × ℝ}
    (hG : DifferentiableAt ℝ G z) :
    jetPartialU G z = fderiv ℝ G z (0, 1, 0, 0, 0) := by
  have hγ : HasDerivAt (fun τ : ℝ ↦ (z.1, τ, z.2.2.1, z.2.2.2.1, z.2.2.2.2))
      (0, 1, 0, 0, 0) z.2.1 :=
    (hasDerivAt_const z.2.1 z.1).prodMk <| (hasDerivAt_id z.2.1).prodMk <|
      (hasDerivAt_const z.2.1 z.2.2.1).prodMk <|
        (hasDerivAt_const z.2.1 z.2.2.2.1).prodMk (hasDerivAt_const z.2.1 z.2.2.2.2)
  exact (hG.hasFDerivAt.comp_hasDerivAt_of_eq z.2.1 hγ rfl).deriv

private lemma jetPartialP_eq_fderiv {G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {z : ℝ × ℝ × ℝ × ℝ × ℝ}
    (hG : DifferentiableAt ℝ G z) :
    jetPartialP G z = fderiv ℝ G z (0, 0, 1, 0, 0) := by
  have hγ : HasDerivAt (fun τ : ℝ ↦ (z.1, z.2.1, τ, z.2.2.2.1, z.2.2.2.2))
      (0, 0, 1, 0, 0) z.2.2.1 :=
    (hasDerivAt_const z.2.2.1 z.1).prodMk <| (hasDerivAt_const z.2.2.1 z.2.1).prodMk <|
      (hasDerivAt_id z.2.2.1).prodMk <|
        (hasDerivAt_const z.2.2.1 z.2.2.2.1).prodMk (hasDerivAt_const z.2.2.1 z.2.2.2.2)
  exact (hG.hasFDerivAt.comp_hasDerivAt_of_eq z.2.2.1 hγ rfl).deriv

private lemma jetPartialQ_eq_fderiv {G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {z : ℝ × ℝ × ℝ × ℝ × ℝ}
    (hG : DifferentiableAt ℝ G z) :
    jetPartialQ G z = fderiv ℝ G z (0, 0, 0, 1, 0) := by
  have hγ : HasDerivAt (fun τ : ℝ ↦ (z.1, z.2.1, z.2.2.1, τ, z.2.2.2.2))
      (0, 0, 0, 1, 0) z.2.2.2.1 :=
    (hasDerivAt_const z.2.2.2.1 z.1).prodMk <| (hasDerivAt_const z.2.2.2.1 z.2.1).prodMk <|
      (hasDerivAt_const z.2.2.2.1 z.2.2.1).prodMk <|
        (hasDerivAt_id z.2.2.2.1).prodMk (hasDerivAt_const z.2.2.2.1 z.2.2.2.2)
  exact (hG.hasFDerivAt.comp_hasDerivAt_of_eq z.2.2.2.1 hγ rfl).deriv

private lemma jetPartialR_eq_fderiv {G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {z : ℝ × ℝ × ℝ × ℝ × ℝ}
    (hG : DifferentiableAt ℝ G z) :
    jetPartialR G z = fderiv ℝ G z (0, 0, 0, 0, 1) := by
  have hγ : HasDerivAt (fun τ : ℝ ↦ (z.1, z.2.1, z.2.2.1, z.2.2.2.1, τ))
      (0, 0, 0, 0, 1) z.2.2.2.2 :=
    (hasDerivAt_const z.2.2.2.2 z.1).prodMk <| (hasDerivAt_const z.2.2.2.2 z.2.1).prodMk <|
      (hasDerivAt_const z.2.2.2.2 z.2.2.1).prodMk <|
        (hasDerivAt_const z.2.2.2.2 z.2.2.2.1).prodMk (hasDerivAt_id z.2.2.2.2)
  exact (hG.hasFDerivAt.comp_hasDerivAt_of_eq z.2.2.2.2 hγ rfl).deriv

/-- For any differentiable function $G : J^3(\mathbb{R}, \mathbb{R}) \to \mathbb{R}$ at $z$, its
Fréchet derivative decomposes into the five coordinate partial derivatives. -/
theorem fderiv_apply_eq_jetPartials {G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {z : ℝ × ℝ × ℝ × ℝ × ℝ}
    (hG : DifferentiableAt ℝ G z) (v : ℝ × ℝ × ℝ × ℝ × ℝ) :
    fderiv ℝ G z v =
      v.1 * jetPartialT G z + v.2.1 * jetPartialU G z + v.2.2.1 * jetPartialP G z +
        v.2.2.2.1 * jetPartialQ G z + v.2.2.2.2 * jetPartialR G z := by
  have hv : v =
      v.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) +
        v.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) +
        v.2.2.1 • ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        v.2.2.2.1 • ((0 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        v.2.2.2.2 • ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [jetPartialT_eq_fderiv hG, jetPartialU_eq_fderiv hG, jetPartialP_eq_fderiv hG,
    jetPartialQ_eq_fderiv hG, jetPartialR_eq_fderiv hG]

/-- When $G$ is differentiable at $z$, `totalDeriv3 F G z` coincides with the directional Fréchet
derivative of $G$ along `totalDerivVec F z`. -/
theorem fderiv_totalDerivVec_eq_totalDeriv3 (F : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    {G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hG : DifferentiableAt ℝ G z) :
    fderiv ℝ G z (totalDerivVec F z) = totalDeriv3 F G z := by
  rw [fderiv_apply_eq_jetPartials hG, totalDerivVec_def, totalDeriv3_def]
  ring

/-- If $u : \mathbb{R} \to \mathbb{R}$ is $C^4$ at $t$, then its 3-jet prolongation `jet3Prolong u`
has derivative $(1, u'(t), u''(t), u'''(t), u''''(t))$ at $t$. -/
theorem hasDerivAt_jet3Prolong {u : ℝ → ℝ} {t : ℝ} (hu : ContDiffAt ℝ 4 u t) :
    HasDerivAt (jet3Prolong u)
      (1, deriv u t, iteratedDeriv 2 u t, iteratedDeriv 3 u t, iteratedDeriv 4 u t) t := by
  have hu1 : ContDiffAt ℝ 3 (deriv u) t := hu.derivWithin (by norm_num)
  have hu2 : ContDiffAt ℝ 2 (deriv (deriv u)) t := hu1.derivWithin (by norm_num)
  have hu3 : ContDiffAt ℝ 1 (deriv (deriv (deriv u))) t := hu2.derivWithin (by norm_num)
  have hd0 : HasDerivAt u (deriv u t) t := (hu.differentiableAt (by norm_num)).hasDerivAt
  have hd1 : HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      (hu1.differentiableAt (by norm_num)).hasDerivAt
  have hd2 : HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u t) t := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      (hu2.differentiableAt (by norm_num)).hasDerivAt
  have hd3 : HasDerivAt (iteratedDeriv 3 u) (iteratedDeriv 4 u t) t := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      (hu3.differentiableAt (by norm_num)).hasDerivAt
  exact (hasDerivAt_id t).prodMk (hd0.prodMk (hd1.prodMk (hd2.prodMk hd3)))

/-- Along any $C^4$ curve $u$ satisfying $u''''(t) = F(j^3 u(t))$ at $t$, the tangent vector to
`jet3Prolong u` at $t$ equals `totalDerivVec F (jet3Prolong u t)`. -/
theorem hasDerivAt_jet3Prolong_totalDerivVec {F : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 4 u t) (hode : iteratedDeriv 4 u t = F (jet3Prolong u t)) :
    HasDerivAt (jet3Prolong u) (totalDerivVec F (jet3Prolong u t)) t := by
  rw [totalDerivVec_def, jet3Prolong_p, jet3Prolong_q, jet3Prolong_r, ← hode]
  exact hasDerivAt_jet3Prolong hu

/-- **Chain-rule bridge for the total derivative on 3-jets**: if $u : \mathbb{R} \to \mathbb{R}$ is
$C^4$ at $t$ with $u''''(t) = F(j^3 u(t))$ and $G : J^3(\mathbb{R}, \mathbb{R}) \to \mathbb{R}$ is
differentiable at $j^3 u(t)$, then $\frac{d}{d\tau} G(j^3 u(\tau))|_{\tau = t} = (X_F G)(j^3 u(t))$.
-/
theorem deriv_comp_jet3Prolong_eq_totalDeriv3 {F G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 4 u t) (hode : iteratedDeriv 4 u t = F (jet3Prolong u t))
    (hG : DifferentiableAt ℝ G (jet3Prolong u t)) :
    deriv (fun τ ↦ G (jet3Prolong u τ)) t = totalDeriv3 F G (jet3Prolong u t) := by
  rw [← fderiv_totalDerivVec_eq_totalDeriv3 F hG]
  exact (hG.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_jet3Prolong_totalDerivVec hu hode)).deriv

end JetSpace

section WunschmannInvariants

/-- The first Bryant / Dunajski–Tod generalized Wünschmann invariant
$W_1 = \frac{9}{4} F_r X_F(F_r) - \frac{3}{2} X_F^2(F_r) + 3 X_F(F_q) - \frac{3}{8} F_r^3
- \frac{3}{2} F_q F_r - 3 F_p$ of a fourth-order ODE $u'''' = F(t, u, u', u'', u''')$. -/
noncomputable def wunschmannW1 (F : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let Fr := jetPartialR F
  let Fq := jetPartialQ F
  let Fp := jetPartialP F
  let dFr := totalDeriv3 F Fr
  let d2Fr := totalDeriv3 F dFr
  let dFq := totalDeriv3 F Fq
  (9 / 4 : ℝ) * Fr z * dFr z - (3 / 2 : ℝ) * d2Fr z + 3 * dFq z -
    (3 / 8 : ℝ) * Fr z ^ 3 - (3 / 2 : ℝ) * Fq z * Fr z - 3 * Fp z

/-- Defining formula for `wunschmannW1`. -/
theorem wunschmannW1_def (F : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) :
    wunschmannW1 F z =
      let Fr := jetPartialR F
      let Fq := jetPartialQ F
      let Fp := jetPartialP F
      let dFr := totalDeriv3 F Fr
      let d2Fr := totalDeriv3 F dFr
      let dFq := totalDeriv3 F Fq
      (9 / 4 : ℝ) * Fr z * dFr z - (3 / 2 : ℝ) * d2Fr z + 3 * dFq z -
        (3 / 8 : ℝ) * Fr z ^ 3 - (3 / 2 : ℝ) * Fq z * Fr z - 3 * Fp z := by
  rfl

/-- The zeroth Bryant / Dunajski–Tod generalized Wünschmann invariant
$W_0 = \frac{11}{1600} F_r^4 - \frac{9}{50} F_r^2 X_F(F_r) - \frac{1}{200} F_r^2 F_q
+ \frac{21}{100} (X_F(F_r))^2 + \frac{1}{50} X_F(F_r) F_q - \frac{9}{100} F_q^2
+ \frac{7}{20} F_r X_F^2(F_r) - \frac{1}{5} X_F^3(F_r) + \frac{3}{10} X_F^2(F_q)
- \frac{1}{4} F_r X_F(F_q)$ of a fourth-order ODE $u'''' = F(t, u, u', u'', u''')$. -/
noncomputable def wunschmannW0 (F : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let Fr := jetPartialR F
  let Fq := jetPartialQ F
  let dFr := totalDeriv3 F Fr
  let d2Fr := totalDeriv3 F dFr
  let d3Fr := totalDeriv3 F d2Fr
  let dFq := totalDeriv3 F Fq
  let d2Fq := totalDeriv3 F dFq
  (11 / 1600 : ℝ) * Fr z ^ 4 - (9 / 50 : ℝ) * Fr z ^ 2 * dFr z -
    (1 / 200 : ℝ) * Fr z ^ 2 * Fq z + (21 / 100 : ℝ) * dFr z ^ 2 +
    (1 / 50 : ℝ) * dFr z * Fq z - (9 / 100 : ℝ) * Fq z ^ 2 +
    (7 / 20 : ℝ) * Fr z * d2Fr z - (1 / 5 : ℝ) * d3Fr z +
    (3 / 10 : ℝ) * d2Fq z - (1 / 4 : ℝ) * Fr z * dFq z

/-- Defining formula for `wunschmannW0`. -/
theorem wunschmannW0_def (F : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) :
    wunschmannW0 F z =
      let Fr := jetPartialR F
      let Fq := jetPartialQ F
      let dFr := totalDeriv3 F Fr
      let d2Fr := totalDeriv3 F dFr
      let d3Fr := totalDeriv3 F d2Fr
      let dFq := totalDeriv3 F Fq
      let d2Fq := totalDeriv3 F dFq
      (11 / 1600 : ℝ) * Fr z ^ 4 - (9 / 50 : ℝ) * Fr z ^ 2 * dFr z -
        (1 / 200 : ℝ) * Fr z ^ 2 * Fq z + (21 / 100 : ℝ) * dFr z ^ 2 +
        (1 / 50 : ℝ) * dFr z * Fq z - (9 / 100 : ℝ) * Fq z ^ 2 +
        (7 / 20 : ℝ) * Fr z * d2Fr z - (1 / 5 : ℝ) * d3Fr z +
        (3 / 10 : ℝ) * d2Fq z - (1 / 4 : ℝ) * Fr z * dFq z := by
  rfl

end WunschmannInvariants

section RationalJetCalculus

private lemma totalDeriv3_congr_of_p_ne_zero (F : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    {G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} (H : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) {z : ℝ × ℝ × ℝ × ℝ × ℝ}
    (hGH : ∀ w : ℝ × ℝ × ℝ × ℝ × ℝ, w.2.2.1 ≠ 0 → G w = H w) (hp : z.2.2.1 ≠ 0) :
    totalDeriv3 F G z = totalDeriv3 F H z := by
  have ht : (fun τ ↦ G (τ, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2)) =
      fun τ ↦ H (τ, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2) :=
    funext fun τ ↦ hGH _ hp
  have hu : (fun τ ↦ G (z.1, τ, z.2.2.1, z.2.2.2.1, z.2.2.2.2)) =
      fun τ ↦ H (z.1, τ, z.2.2.1, z.2.2.2.1, z.2.2.2.2) :=
    funext fun τ ↦ hGH _ hp
  have hp_ev : (fun τ ↦ G (z.1, z.2.1, τ, z.2.2.2.1, z.2.2.2.2)) =ᶠ[𝓝 z.2.2.1]
      fun τ ↦ H (z.1, z.2.1, τ, z.2.2.2.1, z.2.2.2.2) :=
    (eventually_ne_nhds hp).mono fun τ hτ ↦ hGH _ hτ
  have hq : (fun τ ↦ G (z.1, z.2.1, z.2.2.1, τ, z.2.2.2.2)) =
      fun τ ↦ H (z.1, z.2.1, z.2.2.1, τ, z.2.2.2.2) :=
    funext fun τ ↦ hGH _ hp
  have hr : (fun τ ↦ G (z.1, z.2.1, z.2.2.1, z.2.2.2.1, τ)) =
      fun τ ↦ H (z.1, z.2.1, z.2.2.1, z.2.2.2.1, τ) :=
    funext fun τ ↦ hGH _ hp
  simp only [totalDeriv3_def, jetPartialT_def, jetPartialU_def, jetPartialP_def, jetPartialQ_def,
    jetPartialR_def, ht, hu, hq, hr, hp_ev.deriv_eq]

private def HasPQRPartials (G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ)
    (dp dq dr : ℝ) : Prop :=
  (∀ τ : ℝ, G (τ, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2) = G z) ∧
    (∀ τ : ℝ, G (z.1, τ, z.2.2.1, z.2.2.2.1, z.2.2.2.2) = G z) ∧
    HasDerivAt (fun τ ↦ G (z.1, z.2.1, τ, z.2.2.2.1, z.2.2.2.2)) dp z.2.2.1 ∧
    HasDerivAt (fun τ ↦ G (z.1, z.2.1, z.2.2.1, τ, z.2.2.2.2)) dq z.2.2.2.1 ∧
    HasDerivAt (fun τ ↦ G (z.1, z.2.1, z.2.2.1, z.2.2.2.1, τ)) dr z.2.2.2.2

private lemma HasPQRPartials.add {G₁ G₂ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {z : ℝ × ℝ × ℝ × ℝ × ℝ}
    {dp₁ dq₁ dr₁ dp₂ dq₂ dr₂ : ℝ} (h₁ : HasPQRPartials G₁ z dp₁ dq₁ dr₁)
    (h₂ : HasPQRPartials G₂ z dp₂ dq₂ dr₂) :
    HasPQRPartials (fun w ↦ G₁ w + G₂ w) z (dp₁ + dp₂) (dq₁ + dq₂) (dr₁ + dr₂) :=
  ⟨fun τ ↦ by dsimp; rw [h₁.1 τ, h₂.1 τ],
    fun τ ↦ by dsimp; rw [h₁.2.1 τ, h₂.2.1 τ],
    h₁.2.2.1.add h₂.2.2.1, h₁.2.2.2.1.add h₂.2.2.2.1, h₁.2.2.2.2.add h₂.2.2.2.2⟩

private lemma HasPQRPartials.jetPartialP {G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {z : ℝ × ℝ × ℝ × ℝ × ℝ}
    {dp dq dr : ℝ} (h : HasPQRPartials G z dp dq dr) : jetPartialP G z = dp :=
  h.2.2.1.deriv

private lemma HasPQRPartials.jetPartialQ {G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {z : ℝ × ℝ × ℝ × ℝ × ℝ}
    {dp dq dr : ℝ} (h : HasPQRPartials G z dp dq dr) : jetPartialQ G z = dq :=
  h.2.2.2.1.deriv

private lemma HasPQRPartials.jetPartialR {G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {z : ℝ × ℝ × ℝ × ℝ × ℝ}
    {dp dq dr : ℝ} (h : HasPQRPartials G z dp dq dr) : jetPartialR G z = dr :=
  h.2.2.2.2.deriv

private lemma HasPQRPartials.totalDeriv3 (F : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    {G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {z : ℝ × ℝ × ℝ × ℝ × ℝ} {dp dq dr : ℝ}
    (h : HasPQRPartials G z dp dq dr) :
    Papers.arxiv_2112_08712.totalDeriv3 F G z =
      z.2.2.2.1 * dp + z.2.2.2.2 * dq + F z * dr := by
  have ht : jetPartialT G z = 0 := by
    rw [jetPartialT_def, show (fun τ ↦ G (τ, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2)) =
      fun _ ↦ G z from funext h.1]
    exact deriv_const z.1 (G z)
  have hu : jetPartialU G z = 0 := by
    rw [jetPartialU_def, show (fun τ ↦ G (z.1, τ, z.2.2.1, z.2.2.2.1, z.2.2.2.2)) =
      fun _ ↦ G z from funext h.2.1]
    exact deriv_const z.2.1 (G z)
  rw [totalDeriv3_def, ht, hu, h.jetPartialP, h.jetPartialQ, h.jetPartialR]
  ring

private noncomputable def jetMonomial (c : ℝ) (a b k : ℕ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  c * z.2.2.2.1 ^ a * z.2.2.2.2 ^ b / z.2.2.1 ^ k

private lemma hasPQRPartials_jetMonomial (c : ℝ) (a b k : ℕ) {z : ℝ × ℝ × ℝ × ℝ × ℝ}
    (hp : z.2.2.1 ≠ 0) :
    HasPQRPartials (jetMonomial c a b k) z
      (-(c * k * z.2.2.2.1 ^ a * z.2.2.2.2 ^ b) / z.2.2.1 ^ (k + 1))
      (c * a * z.2.2.2.1 ^ (a - 1) * z.2.2.2.2 ^ b / z.2.2.1 ^ k)
      (c * b * z.2.2.2.1 ^ a * z.2.2.2.2 ^ (b - 1) / z.2.2.1 ^ k) := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · unfold jetMonomial
    have hd : HasDerivAt (fun τ : ℝ ↦ c * z.2.2.2.1 ^ a * z.2.2.2.2 ^ b / τ ^ k)
        ((0 * z.2.2.1 ^ k - c * z.2.2.2.1 ^ a * z.2.2.2.2 ^ b *
          ((k : ℝ) * z.2.2.1 ^ (k - 1))) / (z.2.2.1 ^ k) ^ 2) z.2.2.1 :=
      (hasDerivAt_const z.2.2.1 (c * z.2.2.2.1 ^ a * z.2.2.2.2 ^ b)).div
        (hasDerivAt_pow k z.2.2.1) (pow_ne_zero k hp)
    convert hd using 1
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      field_simp [hp]
      ring
  · have hrew : (fun τ : ℝ ↦ jetMonomial c a b k (z.1, z.2.1, z.2.2.1, τ, z.2.2.2.2)) =
        fun τ : ℝ ↦ (c * z.2.2.2.2 ^ b / z.2.2.1 ^ k) * τ ^ a := by
      funext τ; unfold jetMonomial; ring
    rw [hrew]
    convert (hasDerivAt_pow a z.2.2.2.1).const_mul (c * z.2.2.2.2 ^ b / z.2.2.1 ^ k) using 1
    ring
  · have hrew : (fun τ : ℝ ↦ jetMonomial c a b k (z.1, z.2.1, z.2.2.1, z.2.2.2.1, τ)) =
        fun τ : ℝ ↦ (c * z.2.2.2.1 ^ a / z.2.2.1 ^ k) * τ ^ b := by
      funext τ; unfold jetMonomial; ring
    rw [hrew]
    convert (hasDerivAt_pow b z.2.2.2.2).const_mul (c * z.2.2.2.1 ^ a / z.2.2.1 ^ k) using 1
    ring

end RationalJetCalculus

section EulerLagrangeWunschmann

/-- The fourth-order Euler–Lagrange right-hand side
$F(t, x, p, q, r) = -3 \frac{q^3}{p^2} + 4 \frac{q r}{p}$ obtained by multiplying
$u'''' / u' = -3 (u'')^3 / (u')^3 + 4 u''' u'' / (u')^2$ by $u' = p$. -/
noncomputable def eulerLagrangeJetRHS (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  -3 * z.2.2.2.1 ^ 3 / z.2.2.1 ^ 2 + 4 * z.2.2.2.1 * z.2.2.2.2 / z.2.2.1

/-- Defining formula for `eulerLagrangeJetRHS`. -/
theorem eulerLagrangeJetRHS_def (z : ℝ × ℝ × ℝ × ℝ × ℝ) :
    eulerLagrangeJetRHS z =
      -3 * z.2.2.2.1 ^ 3 / z.2.2.1 ^ 2 + 4 * z.2.2.2.1 * z.2.2.2.2 / z.2.2.1 := by
  rfl

private lemma eulerLagrangeJetRHS_eq_monomials :
    eulerLagrangeJetRHS = fun z ↦ jetMonomial (-3) 3 0 2 z + jetMonomial 4 1 1 1 z := by
  funext z
  rw [eulerLagrangeJetRHS_def]
  unfold jetMonomial
  ring

/-- At any noncritical point $u'(t) \ne 0$, the resolved jet equation
$u''''(t) = F(j^3 u(t))$ is equivalent to the fourth-order Euler–Lagrange equation
$u'''' / u' = -3 (u'')^3 / (u')^3 + 4 u''' u'' / (u')^2$. -/
theorem iteratedDeriv_four_eq_eulerLagrangeJetRHS_iff {u : ℝ → ℝ} {t : ℝ} (hp : deriv u t ≠ 0) :
    iteratedDeriv 4 u t = eulerLagrangeJetRHS (jet3Prolong u t) ↔
      iteratedDeriv 4 u t / deriv u t =
        -3 * iteratedDeriv 2 u t ^ 3 / deriv u t ^ 3 +
          4 * iteratedDeriv 3 u t * iteratedDeriv 2 u t / deriv u t ^ 2 := by
  rw [eulerLagrangeJetRHS_def, jet3Prolong_p, jet3Prolong_q, jet3Prolong_r, div_eq_iff hp]
  constructor <;> intro h <;> [rw [h]; rw [h]] <;> field_simp [hp]

/-- `eulerLagrangeJetRHS` is autonomous ($\partial_t F = 0$). -/
@[simp]
theorem jetPartialT_eulerLagrangeJetRHS (z : ℝ × ℝ × ℝ × ℝ × ℝ) :
    jetPartialT eulerLagrangeJetRHS z = 0 := by
  rw [jetPartialT_def]; exact deriv_const z.1 (eulerLagrangeJetRHS z)

/-- `eulerLagrangeJetRHS` is independent of the dependent variable $x$ ($\partial_u F = 0$). -/
@[simp]
theorem jetPartialU_eulerLagrangeJetRHS (z : ℝ × ℝ × ℝ × ℝ × ℝ) :
    jetPartialU eulerLagrangeJetRHS z = 0 := by
  rw [jetPartialU_def]; exact deriv_const z.2.1 (eulerLagrangeJetRHS z)

/-- Partial derivative $F_r = 4 q / p$ of `eulerLagrangeJetRHS` at any regular jet $p \ne 0$. -/
theorem jetPartialR_eulerLagrangeJetRHS {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : z.2.2.1 ≠ 0) :
    jetPartialR eulerLagrangeJetRHS z = 4 * z.2.2.2.1 / z.2.2.1 := by
  rw [eulerLagrangeJetRHS_eq_monomials,
    ((hasPQRPartials_jetMonomial (-3) 3 0 2 hp).add
      (hasPQRPartials_jetMonomial 4 1 1 1 hp)).jetPartialR]
  simp only [div_eq_mul_inv]
  ring

/-- Partial derivative $F_q = -9 q^2 / p^2 + 4 r / p$ of `eulerLagrangeJetRHS` at any regular jet
$p \ne 0$. -/
theorem jetPartialQ_eulerLagrangeJetRHS {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : z.2.2.1 ≠ 0) :
    jetPartialQ eulerLagrangeJetRHS z =
      -9 * z.2.2.2.1 ^ 2 / z.2.2.1 ^ 2 + 4 * z.2.2.2.2 / z.2.2.1 := by
  rw [eulerLagrangeJetRHS_eq_monomials,
    ((hasPQRPartials_jetMonomial (-3) 3 0 2 hp).add
      (hasPQRPartials_jetMonomial 4 1 1 1 hp)).jetPartialQ]
  simp only [div_eq_mul_inv]
  ring

/-- Partial derivative $F_p = 6 q^3 / p^3 - 4 q r / p^2$ of `eulerLagrangeJetRHS` at any regular
jet $p \ne 0$. -/
theorem jetPartialP_eulerLagrangeJetRHS {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : z.2.2.1 ≠ 0) :
    jetPartialP eulerLagrangeJetRHS z =
      6 * z.2.2.2.1 ^ 3 / z.2.2.1 ^ 3 - 4 * z.2.2.2.1 * z.2.2.2.2 / z.2.2.1 ^ 2 := by
  rw [eulerLagrangeJetRHS_eq_monomials,
    ((hasPQRPartials_jetMonomial (-3) 3 0 2 hp).add
      (hasPQRPartials_jetMonomial 4 1 1 1 hp)).jetPartialP]
  simp only [div_eq_mul_inv]
  ring

private lemma dFr_eulerLagrangeJetRHS {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : z.2.2.1 ≠ 0) :
    totalDeriv3 eulerLagrangeJetRHS (jetPartialR eulerLagrangeJetRHS) z =
      -4 * z.2.2.2.1 ^ 2 / z.2.2.1 ^ 2 + 4 * z.2.2.2.2 / z.2.2.1 := by
  rw [totalDeriv3_congr_of_p_ne_zero eulerLagrangeJetRHS (jetMonomial 4 1 0 1)
      (fun w hw ↦ by rw [jetPartialR_eulerLagrangeJetRHS hw]; unfold jetMonomial; ring) hp,
    (hasPQRPartials_jetMonomial 4 1 0 1 hp).totalDeriv3, eulerLagrangeJetRHS_def]
  simp only [div_eq_mul_inv]
  ring

private lemma d2Fr_eulerLagrangeJetRHS {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : z.2.2.1 ≠ 0) :
    totalDeriv3 eulerLagrangeJetRHS
      (totalDeriv3 eulerLagrangeJetRHS (jetPartialR eulerLagrangeJetRHS)) z =
        -4 * z.2.2.2.1 ^ 3 / z.2.2.1 ^ 3 + 4 * z.2.2.2.1 * z.2.2.2.2 / z.2.2.1 ^ 2 := by
  rw [totalDeriv3_congr_of_p_ne_zero eulerLagrangeJetRHS
      (fun w ↦ jetMonomial (-4) 2 0 2 w + jetMonomial 4 0 1 1 w)
      (fun w hw ↦ by rw [dFr_eulerLagrangeJetRHS hw]; unfold jetMonomial; ring) hp,
    ((hasPQRPartials_jetMonomial (-4) 2 0 2 hp).add
      (hasPQRPartials_jetMonomial 4 0 1 1 hp)).totalDeriv3, eulerLagrangeJetRHS_def]
  simp only [div_eq_mul_inv]
  ring

private lemma d3Fr_eulerLagrangeJetRHS {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : z.2.2.1 ≠ 0) :
    totalDeriv3 eulerLagrangeJetRHS
      (totalDeriv3 eulerLagrangeJetRHS
        (totalDeriv3 eulerLagrangeJetRHS (jetPartialR eulerLagrangeJetRHS))) z =
        -4 * z.2.2.2.1 ^ 2 * z.2.2.2.2 / z.2.2.1 ^ 3 + 4 * z.2.2.2.2 ^ 2 / z.2.2.1 ^ 2 := by
  rw [totalDeriv3_congr_of_p_ne_zero eulerLagrangeJetRHS
      (fun w ↦ jetMonomial (-4) 3 0 3 w + jetMonomial 4 1 1 2 w)
      (fun w hw ↦ by rw [d2Fr_eulerLagrangeJetRHS hw]; unfold jetMonomial; ring) hp,
    ((hasPQRPartials_jetMonomial (-4) 3 0 3 hp).add
      (hasPQRPartials_jetMonomial 4 1 1 2 hp)).totalDeriv3, eulerLagrangeJetRHS_def]
  simp only [div_eq_mul_inv]
  ring

private lemma dFq_eulerLagrangeJetRHS {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : z.2.2.1 ≠ 0) :
    totalDeriv3 eulerLagrangeJetRHS (jetPartialQ eulerLagrangeJetRHS) z =
      6 * z.2.2.2.1 ^ 3 / z.2.2.1 ^ 3 - 6 * z.2.2.2.1 * z.2.2.2.2 / z.2.2.1 ^ 2 := by
  rw [totalDeriv3_congr_of_p_ne_zero eulerLagrangeJetRHS
      (fun w ↦ jetMonomial (-9) 2 0 2 w + jetMonomial 4 0 1 1 w)
      (fun w hw ↦ by rw [jetPartialQ_eulerLagrangeJetRHS hw]; unfold jetMonomial; ring) hp,
    ((hasPQRPartials_jetMonomial (-9) 2 0 2 hp).add
      (hasPQRPartials_jetMonomial 4 0 1 1 hp)).totalDeriv3, eulerLagrangeJetRHS_def]
  simp only [div_eq_mul_inv]
  ring

private lemma d2Fq_eulerLagrangeJetRHS {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : z.2.2.1 ≠ 0) :
    totalDeriv3 eulerLagrangeJetRHS
      (totalDeriv3 eulerLagrangeJetRHS (jetPartialQ eulerLagrangeJetRHS)) z =
        6 * z.2.2.2.1 ^ 2 * z.2.2.2.2 / z.2.2.1 ^ 3 - 6 * z.2.2.2.2 ^ 2 / z.2.2.1 ^ 2 := by
  rw [totalDeriv3_congr_of_p_ne_zero eulerLagrangeJetRHS
      (fun w ↦ jetMonomial 6 3 0 3 w + jetMonomial (-6) 1 1 2 w)
      (fun w hw ↦ by rw [dFq_eulerLagrangeJetRHS hw]; unfold jetMonomial; ring) hp,
    ((hasPQRPartials_jetMonomial 6 3 0 3 hp).add
      (hasPQRPartials_jetMonomial (-6) 1 1 2 hp)).totalDeriv3, eulerLagrangeJetRHS_def]
  simp only [div_eq_mul_inv]
  ring

/-- **First generalized Wünschmann invariant of the fourth-order Euler–Lagrange equation**:
at every regular 3-jet $z \in J^3(\mathbb{R}, \mathbb{R})$ with $p = z.2.2.1 \ne 0$, the invariant
$W_1$ of $u'''' = -3 q^3 / p^2 + 4 q r / p$ vanishes identically. -/
theorem wunschmannW1_eulerLagrangeJetRHS {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : z.2.2.1 ≠ 0) :
    wunschmannW1 eulerLagrangeJetRHS z = 0 := by
  rw [wunschmannW1_def]
  dsimp only
  rw [jetPartialR_eulerLagrangeJetRHS hp, jetPartialQ_eulerLagrangeJetRHS hp,
    jetPartialP_eulerLagrangeJetRHS hp, dFr_eulerLagrangeJetRHS hp,
    d2Fr_eulerLagrangeJetRHS hp, dFq_eulerLagrangeJetRHS hp]
  simp only [div_eq_mul_inv]
  ring

/-- **Zeroth generalized Wünschmann invariant of the fourth-order Euler–Lagrange equation**:
at every regular 3-jet $z \in J^3(\mathbb{R}, \mathbb{R})$ with $p = z.2.2.1 \ne 0$, the invariant
$W_0$ of $u'''' = -3 q^3 / p^2 + 4 q r / p$ equals $-\frac{36}{100} S(z)^2$. -/
theorem wunschmannW0_eulerLagrangeJetRHS {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : z.2.2.1 ≠ 0) :
    wunschmannW0 eulerLagrangeJetRHS z = -(36 / 100 : ℝ) * jetSchwarzian z ^ 2 := by
  rw [wunschmannW0_def, jetSchwarzian_def]
  dsimp only
  rw [jetPartialR_eulerLagrangeJetRHS hp, jetPartialQ_eulerLagrangeJetRHS hp,
    dFr_eulerLagrangeJetRHS hp, d2Fr_eulerLagrangeJetRHS hp, d3Fr_eulerLagrangeJetRHS hp,
    dFq_eulerLagrangeJetRHS hp, d2Fq_eulerLagrangeJetRHS hp]
  simp only [div_eq_mul_inv]
  ring

/-- Along the 3-jet prolongation of any curve $u : \mathbb{R} \to \mathbb{R}$ at a noncritical
point $u'(t) \ne 0$, the invariant $W_1$ of `eulerLagrangeJetRHS` vanishes. -/
theorem wunschmannW1_prolong_eulerLagrange {u : ℝ → ℝ} {t : ℝ} (hp : deriv u t ≠ 0) :
    wunschmannW1 eulerLagrangeJetRHS (jet3Prolong u t) = 0 :=
  wunschmannW1_eulerLagrangeJetRHS hp

/-- Along the 3-jet prolongation of any curve $u : \mathbb{R} \to \mathbb{R}$ at a noncritical
point $u'(t) \ne 0$, the invariant $W_0$ of `eulerLagrangeJetRHS` equals
$-\frac{36}{100} S(u)(t)^2$. -/
theorem wunschmannW0_prolong_eulerLagrange {u : ℝ → ℝ} {t : ℝ} (hp : deriv u t ≠ 0) :
    wunschmannW0 eulerLagrangeJetRHS (jet3Prolong u t) =
      -(36 / 100 : ℝ) * Dynamics.schwarzian u t ^ 2 := by
  rw [wunschmannW0_eulerLagrangeJetRHS hp, jetSchwarzian_prolong]

/-- **Wünschmann characterization of vanishing Schwarzian**: at any noncritical point
$u'(t) \ne 0$, both generalized Wünschmann invariants $W_1$ and $W_0$ of the fourth-order
Euler–Lagrange equation vanish at $j^3 u(t)$ if and only if $S(u)(t) = 0$. -/
theorem wunschmann_both_eq_zero_iff_schwarzian_eq_zero {u : ℝ → ℝ} {t : ℝ} (hp : deriv u t ≠ 0) :
    (wunschmannW1 eulerLagrangeJetRHS (jet3Prolong u t) = 0 ∧
        wunschmannW0 eulerLagrangeJetRHS (jet3Prolong u t) = 0) ↔
      Dynamics.schwarzian u t = 0 := by
  rw [wunschmannW1_prolong_eulerLagrange hp, wunschmannW0_prolong_eulerLagrange hp]
  simp

/-- The Schwarzian derivative of `Real.exp` is identically $-1 / 2$. -/
theorem schwarzian_exp (t : ℝ) : Dynamics.schwarzian Real.exp t = -(1 / 2 : ℝ) := by
  have hexp : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have hit (n : ℕ) : iteratedDeriv n Real.exp t = Real.exp t := by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  rw [Dynamics.schwarzian_def, Real.deriv_exp, hit 3, hit 2, div_self hexp]
  norm_num

/-- `Real.exp` satisfies the fourth-order Euler–Lagrange equation $u'''' = F(j^3 u)$ everywhere on
$\mathbb{R}$. -/
theorem iteratedDeriv_four_exp_eq_eulerLagrangeJetRHS (t : ℝ) :
    iteratedDeriv 4 Real.exp t = eulerLagrangeJetRHS (jet3Prolong Real.exp t) := by
  have hexp : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have hit (n : ℕ) : iteratedDeriv n Real.exp t = Real.exp t := by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  rw [eulerLagrangeJetRHS_def, jet3Prolong_p, jet3Prolong_q, jet3Prolong_r, Real.deriv_exp,
    hit 4, hit 2, hit 3]
  field_simp [hexp]
  ring

/-- Along the canonical negative-Schwarzian Euler–Lagrange solution $u = \exp$, the zeroth
generalized Wünschmann invariant equals $-9 / 100$ everywhere. -/
theorem wunschmannW0_prolong_exp (t : ℝ) :
    wunschmannW0 eulerLagrangeJetRHS (jet3Prolong Real.exp t) = -(9 / 100 : ℝ) := by
  have hp : deriv Real.exp t ≠ 0 := by
    rw [Real.deriv_exp]
    exact Real.exp_ne_zero t
  rw [wunschmannW0_prolong_eulerLagrange hp, schwarzian_exp]
  norm_num

/-- Non-vacuity witness: along the smooth Euler–Lagrange solution $u = \exp$, $W_1 = 0$ while
$W_0 = -9 / 100 \ne 0$, confirming that only half of the generalized Wünschmann invariants vanish
when $S(u) \ne 0$. -/
theorem wunschmannW0_prolong_exp_ne_zero (t : ℝ) :
    wunschmannW0 eulerLagrangeJetRHS (jet3Prolong Real.exp t) ≠ 0 := by
  rw [wunschmannW0_prolong_exp]
  norm_num

end EulerLagrangeWunschmann

section PrintedLine173Counterexamples

/-- The formula $\tilde{F}(p, q, r) = -3 \frac{r^3}{p^2} + 4 \frac{q r}{p}$ printed on line 173 of
`arXiv:2112.08712v1` (with $r^3$ in place of $q^3$). -/
noncomputable def printedLine173JetRHS (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  -3 * z.2.2.2.2 ^ 3 / z.2.2.1 ^ 2 + 4 * z.2.2.2.1 * z.2.2.2.2 / z.2.2.1

/-- Defining formula for `printedLine173JetRHS`. -/
theorem printedLine173JetRHS_def (z : ℝ × ℝ × ℝ × ℝ × ℝ) :
    printedLine173JetRHS z =
      -3 * z.2.2.2.2 ^ 3 / z.2.2.1 ^ 2 + 4 * z.2.2.2.1 * z.2.2.2.2 / z.2.2.1 := by
  rfl

private lemma printedLine173JetRHS_eq_monomials :
    printedLine173JetRHS = fun z ↦ jetMonomial (-3) 0 3 2 z + jetMonomial 4 1 1 1 z := by
  funext z
  rw [printedLine173JetRHS_def]
  unfold jetMonomial
  ring

private lemma hasDerivAt_div_add_one_pow (c : ℝ) (k : ℕ) {t : ℝ} (ht : t + 1 ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ c / (s + 1) ^ k) (-(c * k) / (t + 1) ^ (k + 1)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
  have hpow : HasDerivAt (fun s : ℝ ↦ (s + 1) ^ k) ((k : ℝ) * (t + 1) ^ (k - 1) * 1) t :=
    hlin.pow k
  have hdiv := (hasDerivAt_const t c).div hpow (pow_ne_zero k ht)
  convert hdiv using 1
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    field_simp [ht]
    ring

private lemma deriv_inv_add_one_iterates {t : ℝ} (ht : t + 1 ≠ 0) :
    deriv (fun s : ℝ ↦ (s + 1)⁻¹) t = -1 / (t + 1) ^ 2 ∧
      iteratedDeriv 2 (fun s : ℝ ↦ (s + 1)⁻¹) t = 2 / (t + 1) ^ 3 ∧
      iteratedDeriv 3 (fun s : ℝ ↦ (s + 1)⁻¹) t = -6 / (t + 1) ^ 4 ∧
      iteratedDeriv 4 (fun s : ℝ ↦ (s + 1)⁻¹) t = 24 / (t + 1) ^ 5 := by
  have hopen : ∀ᶠ s in 𝓝 t, s + 1 ≠ 0 :=
    (continuousAt_id.add continuousAt_const).eventually_ne ht
  have h0 : (fun s : ℝ ↦ (s + 1)⁻¹) = fun s : ℝ ↦ 1 / (s + 1) ^ 1 := by
    funext s; simp
  have hd1_ev : deriv (fun s : ℝ ↦ (s + 1)⁻¹) =ᶠ[𝓝 t] fun s : ℝ ↦ -1 / (s + 1) ^ 2 := by
    rw [h0]
    refine hopen.mono fun s hs ↦ ?_
    simpa using (hasDerivAt_div_add_one_pow 1 1 hs).deriv
  have hd2_ev : deriv (deriv (fun s : ℝ ↦ (s + 1)⁻¹)) =ᶠ[𝓝 t] fun s : ℝ ↦ 2 / (s + 1) ^ 3 := by
    refine hd1_ev.deriv.trans (hopen.mono fun s hs ↦ ?_)
    rw [(hasDerivAt_div_add_one_pow (-1) 2 hs).deriv]
    ring
  have hd3_ev : deriv (deriv (deriv (fun s : ℝ ↦ (s + 1)⁻¹))) =ᶠ[𝓝 t]
      fun s : ℝ ↦ -6 / (s + 1) ^ 4 := by
    refine hd2_ev.deriv.trans (hopen.mono fun s hs ↦ ?_)
    rw [(hasDerivAt_div_add_one_pow 2 3 hs).deriv]
    ring
  have hd4 : deriv (deriv (deriv (deriv (fun s : ℝ ↦ (s + 1)⁻¹)))) t = 24 / (t + 1) ^ 5 := by
    rw [hd3_ev.deriv_eq, (hasDerivAt_div_add_one_pow (-6) 4 ht).deriv]
    ring
  refine ⟨hd1_ev.eq_of_nhds, ?_, ?_, ?_⟩
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero]; exact hd2_ev.eq_of_nhds
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero]; exact hd3_ev.eq_of_nhds
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero]; exact hd4

/-- **Counterexample to the printed exponent $r^3$ on line 173 (Euler–Lagrange equation)**:
the smooth Möbius function $u(t) = (t + 1)^{-1}$ on $[0, 1]$ has nonvanishing derivative and
vanishing Schwarzian everywhere on $[0, 1]$, satisfies `eulerLagrangeJetRHS` across $[0, 1]$ (in
particular at $t = 0$), and refutes `printedLine173JetRHS` at $t = 0$ ($24 \ne 696$). -/
theorem inv_add_one_eulerLagrange_ne_printedLine173 :
    let u : ℝ → ℝ := fun t ↦ (t + 1)⁻¹
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) u t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, deriv u t ≠ 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Dynamics.schwarzian u t = 0) ∧
      iteratedDeriv 4 u 0 = eulerLagrangeJetRHS (jet3Prolong u 0) ∧
      iteratedDeriv 4 u 0 ≠ printedLine173JetRHS (jet3Prolong u 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
    exact ((contDiffAt_id.add contDiffAt_const).inv ht1)
  · intro t ht
    have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
    rw [(deriv_inv_add_one_iterates ht1).1]
    exact div_ne_zero (by norm_num) (pow_ne_zero 2 ht1)
  · intro t ht
    have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
    obtain ⟨hd1, hd2, hd3, -⟩ := deriv_inv_add_one_iterates ht1
    rw [Dynamics.schwarzian_def, hd1, hd2, hd3]
    field_simp [ht1]
    ring
  · obtain ⟨hd1, hd2, hd3, hd4⟩ := deriv_inv_add_one_iterates (t := 0) (by norm_num)
    rw [eulerLagrangeJetRHS_def, jet3Prolong_p, jet3Prolong_q, jet3Prolong_r, hd1, hd2, hd3, hd4]
    norm_num
  · obtain ⟨hd1, hd2, hd3, hd4⟩ := deriv_inv_add_one_iterates (t := 0) (by norm_num)
    rw [printedLine173JetRHS_def, jet3Prolong_p, jet3Prolong_q, jet3Prolong_r, hd1, hd2, hd3, hd4]
    norm_num

private lemma jetPartialR_printedLine173JetRHS {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : z.2.2.1 ≠ 0) :
    jetPartialR printedLine173JetRHS z =
      -9 * z.2.2.2.2 ^ 2 / z.2.2.1 ^ 2 + 4 * z.2.2.2.1 / z.2.2.1 := by
  rw [printedLine173JetRHS_eq_monomials,
    ((hasPQRPartials_jetMonomial (-3) 0 3 2 hp).add
      (hasPQRPartials_jetMonomial 4 1 1 1 hp)).jetPartialR]
  simp only [div_eq_mul_inv]
  ring

private lemma jetPartialQ_printedLine173JetRHS {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : z.2.2.1 ≠ 0) :
    jetPartialQ printedLine173JetRHS z = 4 * z.2.2.2.2 / z.2.2.1 := by
  rw [printedLine173JetRHS_eq_monomials,
    ((hasPQRPartials_jetMonomial (-3) 0 3 2 hp).add
      (hasPQRPartials_jetMonomial 4 1 1 1 hp)).jetPartialQ]
  simp only [div_eq_mul_inv]
  ring

private lemma jetPartialP_printedLine173JetRHS {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : z.2.2.1 ≠ 0) :
    jetPartialP printedLine173JetRHS z =
      6 * z.2.2.2.2 ^ 3 / z.2.2.1 ^ 3 - 4 * z.2.2.2.1 * z.2.2.2.2 / z.2.2.1 ^ 2 := by
  rw [printedLine173JetRHS_eq_monomials,
    ((hasPQRPartials_jetMonomial (-3) 0 3 2 hp).add
      (hasPQRPartials_jetMonomial 4 1 1 1 hp)).jetPartialP]
  simp only [div_eq_mul_inv]
  ring

private lemma dFr_printedLine173JetRHS {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : z.2.2.1 ≠ 0) :
    totalDeriv3 printedLine173JetRHS (jetPartialR printedLine173JetRHS) z =
      54 * z.2.2.2.2 ^ 4 / z.2.2.1 ^ 4 - 54 * z.2.2.2.1 * z.2.2.2.2 ^ 2 / z.2.2.1 ^ 3 -
        4 * z.2.2.2.1 ^ 2 / z.2.2.1 ^ 2 + 4 * z.2.2.2.2 / z.2.2.1 := by
  rw [totalDeriv3_congr_of_p_ne_zero printedLine173JetRHS
      (fun w ↦ jetMonomial (-9) 0 2 2 w + jetMonomial 4 1 0 1 w)
      (fun w hw ↦ by rw [jetPartialR_printedLine173JetRHS hw]; unfold jetMonomial; ring) hp,
    ((hasPQRPartials_jetMonomial (-9) 0 2 2 hp).add
      (hasPQRPartials_jetMonomial 4 1 0 1 hp)).totalDeriv3, printedLine173JetRHS_def]
  simp only [div_eq_mul_inv]
  ring

private lemma d2Fr_printedLine173JetRHS {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : z.2.2.1 ≠ 0) :
    totalDeriv3 printedLine173JetRHS
      (totalDeriv3 printedLine173JetRHS (jetPartialR printedLine173JetRHS)) z =
        -648 * z.2.2.2.2 ^ 6 / z.2.2.1 ^ 6 +
          972 * z.2.2.2.1 * z.2.2.2.2 ^ 4 / z.2.2.1 ^ 5 -
          270 * z.2.2.2.1 ^ 2 * z.2.2.2.2 ^ 2 / z.2.2.1 ^ 4 -
          66 * z.2.2.2.2 ^ 3 / z.2.2.1 ^ 3 +
          8 * z.2.2.2.1 ^ 3 / z.2.2.1 ^ 3 +
          4 * z.2.2.2.1 * z.2.2.2.2 / z.2.2.1 ^ 2 := by
  have hd := (((hasPQRPartials_jetMonomial 54 0 4 4 hp).add
    (hasPQRPartials_jetMonomial (-54) 1 2 3 hp)).add
      (hasPQRPartials_jetMonomial (-4) 2 0 2 hp)).add
        (hasPQRPartials_jetMonomial 4 0 1 1 hp)
  rw [totalDeriv3_congr_of_p_ne_zero printedLine173JetRHS
      (fun w ↦ ((jetMonomial 54 0 4 4 w + jetMonomial (-54) 1 2 3 w) +
        jetMonomial (-4) 2 0 2 w) + jetMonomial 4 0 1 1 w)
      (fun w hw ↦ by rw [dFr_printedLine173JetRHS hw]; unfold jetMonomial; ring) hp,
    hd.totalDeriv3, printedLine173JetRHS_def]
  simp only [div_eq_mul_inv]
  ring

private lemma d3Fr_printedLine173JetRHS_at_base :
    totalDeriv3 printedLine173JetRHS
      (totalDeriv3 printedLine173JetRHS
        (totalDeriv3 printedLine173JetRHS (jetPartialR printedLine173JetRHS)))
      (0, 0, 1, 0, 1) = 13234 := by
  have hp : ((0, 0, 1, 0, 1) : ℝ × ℝ × ℝ × ℝ × ℝ).2.2.1 ≠ 0 := by norm_num
  have hd := (((((hasPQRPartials_jetMonomial (-648) 0 6 6 hp).add
    (hasPQRPartials_jetMonomial 972 1 4 5 hp)).add
      (hasPQRPartials_jetMonomial (-270) 2 2 4 hp)).add
        (hasPQRPartials_jetMonomial (-66) 0 3 3 hp)).add
          (hasPQRPartials_jetMonomial 8 3 0 3 hp)).add
            (hasPQRPartials_jetMonomial 4 1 1 2 hp)
  rw [totalDeriv3_congr_of_p_ne_zero printedLine173JetRHS
      (fun w ↦ (((((jetMonomial (-648) 0 6 6 w + jetMonomial 972 1 4 5 w) +
        jetMonomial (-270) 2 2 4 w) + jetMonomial (-66) 0 3 3 w) +
          jetMonomial 8 3 0 3 w) + jetMonomial 4 1 1 2 w))
      (fun w hw ↦ by rw [d2Fr_printedLine173JetRHS hw]; unfold jetMonomial; ring) hp,
    hd.totalDeriv3, printedLine173JetRHS_def]
  norm_num

private lemma dFq_printedLine173JetRHS {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hp : z.2.2.1 ≠ 0) :
    totalDeriv3 printedLine173JetRHS (jetPartialQ printedLine173JetRHS) z =
      -12 * z.2.2.2.2 ^ 3 / z.2.2.1 ^ 3 + 12 * z.2.2.2.1 * z.2.2.2.2 / z.2.2.1 ^ 2 := by
  rw [totalDeriv3_congr_of_p_ne_zero printedLine173JetRHS (jetMonomial 4 0 1 1)
      (fun w hw ↦ by rw [jetPartialQ_printedLine173JetRHS hw]; unfold jetMonomial; ring) hp,
    (hasPQRPartials_jetMonomial 4 0 1 1 hp).totalDeriv3, printedLine173JetRHS_def]
  simp only [div_eq_mul_inv]
  ring

private lemma d2Fq_printedLine173JetRHS_at_base :
    totalDeriv3 printedLine173JetRHS
      (totalDeriv3 printedLine173JetRHS (jetPartialQ printedLine173JetRHS))
      (0, 0, 1, 0, 1) = 120 := by
  have hp : ((0, 0, 1, 0, 1) : ℝ × ℝ × ℝ × ℝ × ℝ).2.2.1 ≠ 0 := by norm_num
  have hd := (hasPQRPartials_jetMonomial (-12) 0 3 3 hp).add
    (hasPQRPartials_jetMonomial 12 1 1 2 hp)
  rw [totalDeriv3_congr_of_p_ne_zero printedLine173JetRHS
      (fun w ↦ jetMonomial (-12) 0 3 3 w + jetMonomial 12 1 1 2 w)
      (fun w hw ↦ by rw [dFq_printedLine173JetRHS hw]; unfold jetMonomial; ring) hp,
    hd.totalDeriv3, printedLine173JetRHS_def]
  norm_num

private lemma jet3Prolong_cubic_zero :
    jet3Prolong (fun t : ℝ ↦ t + t ^ 3 / 6) 0 = (0, 0, 1, 0, 1) := by
  have hd1 : deriv (fun t : ℝ ↦ t + t ^ 3 / 6) = fun t : ℝ ↦ 1 + t ^ 2 / 2 := by
    ext t
    have h : HasDerivAt (fun s : ℝ ↦ s + s ^ 3 / 6) (1 + (3 : ℝ) * t ^ 2 / 6) t :=
      (hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 6)
    rw [h.deriv]
    ring
  have hd2 : deriv (fun t : ℝ ↦ 1 + t ^ 2 / 2) = fun t : ℝ ↦ t := by
    ext t
    have h : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 / 2) (0 + (2 : ℝ) * t ^ 1 / 2) t :=
      (hasDerivAt_const t 1).add ((hasDerivAt_pow 2 t).div_const 2)
    rw [h.deriv]
    ring
  have hd3 : deriv (fun t : ℝ ↦ t) = fun _ : ℝ ↦ 1 := by
    ext t
    exact deriv_id t
  rw [jet3Prolong_def]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd1, hd2, hd3]
  norm_num

/-- **Counterexample to the printed exponent $r^3$ on line 173 (Wünschmann invariants)**:
on the $C^\infty$, everywhere-regular curve $u(t) = t + t^3 / 6$, evaluating the generalized
Wünschmann invariants of `printedLine173JetRHS` at $t = 0$ yields $W_1 = 1359 / 8 \ne 0$ and
$W_0 = -769941 / 1600 \ne -\frac{36}{100} S(u)(0)^2$. -/
theorem printedLine173JetRHS_wunschmann_counterexample :
    let u : ℝ → ℝ := fun t ↦ t + t ^ 3 / 6
    ContDiff ℝ (⊤ : ℕ∞) u ∧
      (∀ t : ℝ, deriv u t ≠ 0) ∧
      wunschmannW1 printedLine173JetRHS (jet3Prolong u 0) ≠ 0 ∧
      wunschmannW0 printedLine173JetRHS (jet3Prolong u 0) ≠
        -(36 / 100 : ℝ) * Dynamics.schwarzian u 0 ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro t
    have h : HasDerivAt (fun s : ℝ ↦ s + s ^ 3 / 6) (1 + (3 : ℝ) * t ^ 2 / 6) t :=
      (hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 6)
    rw [h.deriv]
    positivity
  · rw [jet3Prolong_cubic_zero, wunschmannW1_def]
    dsimp only
    have hp : ((0, 0, 1, 0, 1) : ℝ × ℝ × ℝ × ℝ × ℝ).2.2.1 ≠ 0 := by norm_num
    rw [jetPartialR_printedLine173JetRHS hp, jetPartialQ_printedLine173JetRHS hp,
      jetPartialP_printedLine173JetRHS hp, dFr_printedLine173JetRHS hp,
      d2Fr_printedLine173JetRHS hp, dFq_printedLine173JetRHS hp]
    norm_num
  · rw [← jetSchwarzian_prolong, jet3Prolong_cubic_zero, wunschmannW0_def, jetSchwarzian_def]
    dsimp only
    have hp : ((0, 0, 1, 0, 1) : ℝ × ℝ × ℝ × ℝ × ℝ).2.2.1 ≠ 0 := by norm_num
    rw [jetPartialR_printedLine173JetRHS hp, jetPartialQ_printedLine173JetRHS hp,
      dFr_printedLine173JetRHS hp, d2Fr_printedLine173JetRHS hp,
      d3Fr_printedLine173JetRHS_at_base, dFq_printedLine173JetRHS hp,
      d2Fq_printedLine173JetRHS_at_base]
    norm_num

end PrintedLine173Counterexamples

end Papers.arxiv_2112_08712

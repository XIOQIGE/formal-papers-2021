# New Insights in Smoothness and Strong Convexity with Improved Convergence of Gradient Descent (`arXiv:2110.15470`)

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Lu Zhang, Jiani Wang, and Hui Zhang,
*New insights in smoothness and strong convexity with improved convergence of gradient descent*
(`arXiv:2110.15470`, 2021-10-28).

## Formalization Notes

The notes below record two statement discrepancies identified while formalizing Lu Zhang, Jiani
Wang, and Hui Zhang, *New insights in smoothness and strong convexity with improved convergence of
gradient descent* (`arXiv:2110.15470`, submitted 2021-10-28,
`main.tex`). Standard positivity guards for reciprocals (`0 < L`,
`0 < μ`, `μ < L`) are made explicit as routine domain hypotheses and are not listed below.

---

### 1. Section 3.2, Unlabelled Corollary (``, `main.tex` lines 331–340)

#### Compiled statement in `arXiv:2110.15470`

For a differentiable function $f : \mathbb{R}^d \to \mathbb{R}$, the corollary states that $f$ is
$\mu$-strongly convex if and only if one of the following conditions holds for all
$x, y \in \mathbb{R}^d$:
- `\eqref{psc1}`: $\langle \nabla f(x) - \nabla f(y), x - y \rangle \leq \frac{1}{\mu}\|\nabla f(x) - \nabla f(y)\|^2$,
- `\eqref{psc2}`: $f(y) \leq f(x) + \langle \nabla f(x), y - x \rangle + \frac{1}{2\mu}\|\nabla f(x) - \nabla f(y)\|^2$,
- `\eqref{psc3}`: $\|\nabla f(x) - \nabla f(y)\| \geq \mu\|x - y\|$.

#### Discrepancy analysis

For $\mu > 0$ and any differentiable $f : \mathbb{R}^d \to \mathbb{R}$, the forward implications
($\mu$-strong convexity implies `\eqref{psc1}`, `\eqref{psc2}`, and `\eqref{psc3}`) hold
unconditionally. For the converse implications, the omitted proof (`main.tex` line 342, referring
to the argument of Corollary `\ref{cor1}`) substitutes $x = \nabla f^*(u)$ and $y = \nabla f^*(v)$
into the dual inequalities `\eqref{dsc2}` and `\eqref{dsc3}` using $(\nabla f)^{-1} = \nabla f^*$.
That substitution relies on two properties that follow from $\mu$-strong convexity ($\mu > 0$) but
do not follow from differentiability together with `\eqref{psc1}`–`\eqref{psc3}` alone:

1. **Convexity of $f$**: For $d \ge 1$ and $\mu > 0$, the smooth concave quadratic
   $f(x) = -\frac{\mu}{2}\|x\|^2 = -\mu\,\varphi_0(x)$ has $\nabla f(x) = -\mu x$ and satisfies
   `\eqref{psc1}` ($-\mu\|x - y\|^2 \le \mu\|x - y\|^2$), `\eqref{psc2}`
   ($-\frac{\mu}{2}\|x - y\|^2 \le \frac{\mu}{2}\|x - y\|^2$), and `\eqref{psc3}` with equality
   ($\mu\|x - y\| = \mu\|x - y\|$), yet $f - \mu\varphi_0 = -\frac{3\mu}{2}\|x\|^2$ is not convex,
   so $f$ is not $\mu$-strongly convex.
2. **Surjectivity of $\nabla f$ for `\eqref{psc1}` and `\eqref{psc2}`**: Even when $f$ is convex
   and differentiable, `\eqref{psc1}` and `\eqref{psc2}` hold trivially along any subspace in the
   kernel of a rank-deficient Hessian because both sides vanish there. On $\mathbb{R}^2$ with
   $\mu > 0$, the convex quadratic $f(x_1, x_2) = \mu x_1^2$ has $\nabla f(x_1, x_2) = (2\mu x_1, 0)$
   and satisfies `\eqref{psc1}` ($2\mu(x_1 - y_1)^2 \le 4\mu(x_1 - y_1)^2$) and `\eqref{psc2}`
   ($\mu(y_1 - x_1)^2 \le 2\mu(x_1 - y_1)^2$) for all $x, y \in \mathbb{R}^2$, yet vanishes
   identically along the $x_2$-axis and is therefore not $\mu$-strongly convex.

#### Formalized counterexamples and repaired equivalences (`StrongConvexityGrad.lean`)

- **Unconditional forward necessity**:
  - `Papers.arxiv_2110_15470.IsStronglyConvex.inner_grad_le_inv_norm_sq`
  - `Papers.arxiv_2110_15470.IsStronglyConvex.apply_le_add_inner_add_inv_norm_grad_sq`
  - `Papers.arxiv_2110_15470.IsStronglyConvex.mul_norm_le_norm_grad_sub`
- **Counterexamples**:
  - `Papers.arxiv_2110_15470.counterexample_cor3_3_concave_quadratic`: on
    `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`, `0 < μ`), `f(x) = -μ * quadPotential x` is
    differentiable and satisfies `\eqref{psc1}`, `\eqref{psc2}`, and `\eqref{psc3}`, while
    `¬ IsStronglyConvex μ f`.
  - `Papers.arxiv_2110_15470.counterexample_cor3_3_convex_deficient_rank`: on
    `EuclideanSpace ℝ (Fin 2)` (`0 < μ`), `f(x) = μ * (x 0) ^ 2` is differentiable, convex on
    `Set.univ`, and non-constant, and satisfies `\eqref{psc1}` and `\eqref{psc2}`, while
    `¬ IsStronglyConvex μ f`.
- **Sharp repaired equivalences**:
  - `Papers.arxiv_2110_15470.isStronglyConvex_iff_convexOn_and_norm_grad_ge`: for differentiable
    $f$ and $0 < \mu$, `IsStronglyConvex μ f` is equivalent to `ConvexOn ℝ Set.univ f` together
    with `\eqref{psc3}`.
  - `Papers.arxiv_2110_15470.isStronglyConvex_iff_convexOn_surjective_and_psc1` and
    `Papers.arxiv_2110_15470.isStronglyConvex_iff_convexOn_surjective_and_psc2` (bundled in
    `Papers.arxiv_2110_15470.isStronglyConvex_primal_grad_repaired_tfae`): for differentiable $f$
    and $0 < \mu$, `IsStronglyConvex μ f` is equivalent to `ConvexOn ℝ Set.univ f`,
    `Function.Surjective (gradient f)`, and either `\eqref{psc1}` or `\eqref{psc2}`.

---

### 2. Section 3.3, Unlabelled Proposition (``, `\eqref{sm-sc1}`, `main.tex` line 350)

#### Compiled statement in `arXiv:2110.15470`

For a differentiable function $f : \mathbb{R}^d \to \mathbb{R}$, equation `\eqref{sm-sc1}` states
that $f$ is $L$-smooth and $\mu$-strongly convex if and only if
$$
\langle \nabla f(x) - \nabla f(y), x - y \rangle
  \leq \frac{L\mu}{L + \mu}\|x - y\|^2 + \frac{1}{L + \mu}\|\nabla f(x) - \nabla f(y)\|^2,
  \quad \forall x, y \in \mathbb{R}^d.
$$
(In `\eqref{sm-sc2}` at lines 351–353, the trailing quantifier is also written
`\forall u, v \in \mathbb{R}^d` for an expression in $x, y$; the formalization quantifies over
$x, y \in \mathbb{R}^d$.)

#### Discrepancy analysis

Applying Corollary `\ref{cor2}` (`\eqref{psm1}`) to the shifted function
$\tilde{f} = f - \mu\varphi_0$ with smoothness constant $L - \mu > 0$ (`main.tex` line 345) gives
$$
\langle (\nabla f(x) - \mu x) - (\nabla f(y) - \mu y), x - y \rangle
  \geq \frac{1}{L - \mu}\|(\nabla f(x) - \nabla f(y)) - \mu(x - y)\|^2,
$$
which rearranges to the opposite inequality direction (`≥`), matching Nesterov's coercion
inequality (*Introductory Lectures on Convex Optimization*, 2004, Theorem 2.1.12, cited at
`main.tex` line 357):
$$
\langle \nabla f(x) - \nabla f(y), x - y \rangle
  \geq \frac{L\mu}{L + \mu}\|x - y\|^2 + \frac{1}{L + \mu}\|\nabla f(x) - \nabla f(y)\|^2.
$$
With `≤` as printed, neither implication holds on $\mathbb{R}^d$ for $d \ge 1$ (e.g., for
$\mu = 1, L = 3$, a quadratic $f(x) = \frac{c}{2}\|x\|^2$ has $1 \le c \le 3$ iff
$(c - 1)(3 - c) \ge 0$, whereas the printed `≤` inequality asks for $(c - 1)(c - 3) \ge 0$, i.e.,
$c \le 1$ or $c \ge 3$).

#### Formalized counterexamples and repaired equivalence (`SmoothStronglyConvex.lean`)

- **Counterexamples to the printed `≤` direction**:
  - `Papers.arxiv_2110_15470.counterexample_prop3_5_sm_sc1_necessity`: on
    `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), `f(x) = ‖x‖ ^ 2` (`c = 2`) is differentiable,
    `3`-smooth, and `1`-strongly convex, yet violates `\eqref{sm-sc1}` with `≤`.
  - `Papers.arxiv_2110_15470.counterexample_prop3_5_sm_sc1_sufficiency`: on
    `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), `f(x) = 5 * ‖x‖ ^ 2` (`c = 10`) is differentiable
    and satisfies `\eqref{sm-sc1}` with `≤` for `μ = 1, L = 3`, yet `¬ IsSmooth 3 f`.
- **Sharp repaired equivalence**:
  - `Papers.arxiv_2110_15470.isSmooth_and_isStronglyConvex_iff_coercivity` (combined with the
    exact interpolation condition
    `Papers.arxiv_2110_15470.isSmooth_and_isStronglyConvex_iff_interpolation` in
    `Papers.arxiv_2110_15470.isSmooth_and_isStronglyConvex_tfae`): for differentiable $f$ with
    $0 \le \mu \le L$ and $0 < L$, `IsSmooth L f ∧ IsStronglyConvex μ f` holds if and only if the
    `≥` coercion inequality holds for all $x, y \in \mathbb{R}^d$.

## Source & Attribution

- **Title**: *New insights in smoothness and strong convexity with improved convergence of gradient
  descent*
- **Author(s)**: Lu Zhang, Jiani Wang, Hui Zhang
- **Copyright**: Copyright © 2021 Lu Zhang, Jiani Wang, Hui Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.15470 (`arXiv:2110.15470`, submitted 2021-10-28); arXiv
  math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2110_15470.lean`,
  `Papers/arxiv_2110_15470/*.lean`) and companion `README.md` is an AI-generated
  mathematical formalization adapted from the source preprint, translating all definitions,
  equivalent primal and Fenchel-dual characterizations of smoothness and strong convexity,
  symmetric positive-definite quadratic examples, and improved linear convergence bounds for
  gradient descent into Lean 4 on `EuclideanSpace ℝ (Fin d)`. Two statement discrepancies in
  `arXiv:2110.15470` are documented in `## Formalization Notes` alongside compiling counterexamples
  and repaired equivalences. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Formalization Scope and Module Structure

- **Umbrella module**: [`Papers/arxiv_2110_15470.lean`](Papers/arxiv_2110_15470/)
  (`'Papers.arxiv_2110_15470'`, all declarations strictly inside
  `namespace Papers.arxiv_2110_15470`).
- **Mathematical scope**: Every definition, lemma, proposition, corollary, and worked example in
  `main.tex` (`arXiv:2110.15470`) is formalized directly on
  `EuclideanSpace ℝ (Fin d)` under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero extra axioms and zero `sorry`s.

| Module | Source section (`main.tex`) | Key Lean declarations (`namespace Papers.arxiv_2110_15470`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2110_15470/Defs.lean) | Sections 1, 2.1 & 2.2 (lines 106–204) | `quadPotential`, `gradDescentStep`, `gradDescentIter`, `quadApproxSubproblem`, `isMinOn_gradDescentStep`, `relBregman_ratio_iff`, `IsSmooth`, `IsStronglyConvex`, `isSmooth_iff_convexOn_sub`, `isStronglyConvex_iff_convexOn_sub` |
| [`Duality.lean`](Papers/arxiv_2110_15470/Duality.lean) | Section 3 preliminaries (lines 206–246, 280) | `conj`, `conjReal`, `subdiff`, `convexOn_sub_iff_convexOn_conjReal_sub`, `fenchel_subdiff_tfae`, `opInv_subdiff_conj_eq_subdiff`, `convexOn_univ_tfae`, `InGammaClass`, `inGammaClass_add_quadPotential` |
| [`Smoothness.lean`](Papers/arxiv_2110_15470/Smoothness.lean) | Section 3.1 (lines 229–304) | `isSmooth_iff_comb`, `isSmooth_iff_grad_mono_upper`, `isSmooth_iff_quad_upper_norm_sub`, `isSmooth_primal_tfae`, `InGammaClass.isSmooth_dual_tfae`, `isSmooth_iff_cocoercive_of_convexOn`, `isSmooth_iff_grad_norm_lower_of_convexOn`, `isSmooth_iff_grad_lipschitz_of_convexOn`, `isSmooth_of_convexOn_full_tfae`, `convexOn_and_isSmooth_tfae`, `isSmooth_neg_quadPotential_and_not_grad_lipschitz` |
| [`StrongConvexity.lean`](Papers/arxiv_2110_15470/StrongConvexity.lean) | Section 3.2 primal & dual (lines 305–327) | `isStronglyConvex_primal_tfae`, `IsStronglyConvex.inGammaClass`, `IsStronglyConvex.isSmooth_conjReal`, `isStronglyConvex_dual_tfae` |
| [`MatrixQuadratic.lean`](Papers/arxiv_2110_15470/MatrixQuadratic.lean) | Section 3.2 matrix example (line 329) | `matrixQuadForm`, `minEigenvalue`, `conjReal_matrixQuadForm`, `isStronglyConvex_matrixQuadForm`, `isSmooth_conjReal_matrixQuadForm` |
| [`StrongConvexityGrad.lean`](Papers/arxiv_2110_15470/StrongConvexityGrad.lean) | Section 3.2 primal gradient corollary (lines 331–342) | `IsStronglyConvex.inner_grad_le_inv_norm_sq`, `IsStronglyConvex.apply_le_add_inner_add_inv_norm_grad_sq`, `IsStronglyConvex.mul_norm_le_norm_grad_sub`, `counterexample_cor3_3_concave_quadratic`, `counterexample_cor3_3_convex_deficient_rank`, `isStronglyConvex_primal_grad_repaired_tfae` |
| [`SmoothStronglyConvex.lean`](Papers/arxiv_2110_15470/SmoothStronglyConvex.lean) | Section 3.3 (lines 344–357) | `isSmooth_and_isStronglyConvex_iff_shifted`, `counterexample_prop3_5_sm_sc1_necessity`, `counterexample_prop3_5_sm_sc1_sufficiency`, `isSmooth_and_isStronglyConvex_iff_coercivity`, `isSmooth_and_isStronglyConvex_iff_interpolation`, `isSmooth_and_isStronglyConvex_tfae` |
| [`GradientDescent.lean`](Papers/arxiv_2110_15470/GradientDescent.lean) | Section 4 (lines 359–394) | `optimalSet`, `optimalValue`, `IsPolyakLojasiewicz`, `isPolyakLojasiewicz_iff_tauCeti`, `gradDescentIter_linear_convergence`, `gradDescentIter_improved_linear_convergence`, `improved_rate_lt_classical_rate`, `coupledQuadraticBench_joint_witness` |

## Non-Vacuity & Soundness Notes

- **Joint intended-domain inhabitation**:
  `Papers.arxiv_2110_15470.coupledQuadraticBench_joint_witness` instantiates the coupled
  non-diagonal quadratic $f(x_0, x_1) = x_0^2 + x_0 x_1 + x_1^2 - x_0 + x_1$ on
  `EuclideanSpace ℝ (Fin 2)` ($\mu = 1, L = 3, \nu = 1$, unique minimizer $(1, -1)$ with
  `optimalValue = -1`) and simultaneously verifies smoothness, strong convexity, membership in
  $\Gamma(\mathbb{R}^2)$, the Polyak–Łojasiewicz inequality, and the strict contraction rate
  improvement $(L - \nu)/(L + \nu) = 1/2 < 2/3 = 1 - \nu / L$.
- **Formalization notes**: two statement discrepancies in Section 3.2 (``) and Section 3.3
  (`\eqref{sm-sc1}`) of `arXiv:2110.15470` are recorded in `## Formalization Notes` with
  counterexamples and sharp repaired equivalences.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build 'Papers.arxiv_2110_15470.Defs' 'Papers.arxiv_2110_15470.Duality' 'Papers.arxiv_2110_15470.Smoothness' 'Papers.arxiv_2110_15470.StrongConvexity' 'Papers.arxiv_2110_15470.MatrixQuadratic' 'Papers.arxiv_2110_15470.StrongConvexityGrad' 'Papers.arxiv_2110_15470.SmoothStronglyConvex' 'Papers.arxiv_2110_15470.GradientDescent'
lake exe module-system 'Papers.arxiv_2110_15470'
lake exe axioms --module 'Papers.arxiv_2110_15470'
```

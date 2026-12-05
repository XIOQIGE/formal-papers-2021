# Formalization of `arXiv:2104.11484` — *Preservation of log-Hölder coefficients of the vorticity in the transport equation*

## Formalization Notes

The notes below record statement discrepancies identified while formalizing the compiled source
`main.tex` of Dongho Chae and In-Jee Jeong, *Preservation of
log-Hölder coefficients of the vorticity in the transport equation* (`arXiv:2104.11484`, published
in *J. Differential Equations*, 2023, https://doi.org/10.1016/j.jde.2022.11.017).

### 1. Theorem 1.3 (`\eqref{vorr}`): Unguarded interchange of $\lim_{r \to 0} \sup_{\beta \in B_r(\alpha)}$ and $\int_0^t \cdots d\tau$, and dropping $|\nabla u(\varphi(\beta, \tau), \tau)|$

- **Source location**: `main.tex`, Theorem 1.3 (lines
  341–363) and Proof of Theorem 1.3, equation `\eqref{vorr}` (lines 474–484).
- **Note**: Two related gaps occur in `\eqref{vorr}`:
  1. **Limit–integral interchange (lines 478–483)**: The proof moves
     $\lim_{r \to 0} \sup_{\beta \in B_r(\alpha)}$ inside the time integral over $\tau \in [0, t]$:
     $$
     \lim_{r \to 0} \sup_{\beta \in B_r(\alpha)}
       \int_0^t |\nabla u(\varphi(\alpha, \tau), \tau)|
       \frac{|\nabla u(\varphi(\alpha, \tau), \tau) - \nabla u(\varphi(\beta, \tau), \tau)|}
            {(\log(1 / |\varphi(\alpha, \tau) - \varphi(\beta, \tau)|))^{-\gamma_1}}
       \frac{(\log(1 / |\varphi(\alpha, \tau) - \varphi(\beta, \tau)|))^{-\gamma_1}}
            {(\log(1 / |\alpha - \beta|))^{-\gamma}}\,d\tau
     $$
     is bounded above by
     $$
     \int_0^t [u(\tau)]_{1; \varphi(\alpha, \tau)}
       [\nabla u(\tau)]_{(\log(1/s))^{-\gamma_1}; \varphi(\alpha, \tau)}
       \lim_{r \to 0} \sup_{\beta \in B_r(\alpha)}
       \frac{(\log(1 / |\varphi(\alpha, \tau) - \varphi(\beta, \tau)|))^{-\gamma_1}}
            {(\log(1 / |\alpha - \beta|))^{-\gamma}}\,d\tau = 0.
     $$
     Moving $\lim_{r \to 0} \sup_{\beta \in B_r(\alpha)}$ inside $\int_0^t \cdots d\tau$ requires
     an integrable dominating function on $[0, t]$ bounding the spatial difference quotients
     uniformly over a fixed ball $B_{r_0}(\alpha)$ (e.g., via dominated convergence). Finiteness of
     the time integral of the pointwise asymptotic coefficient
     $\int_0^t [u(\tau)]_{1; \varphi(x_0, \tau)} [\nabla u(\tau)]_{(\log(1/s))^{-\gamma_1};
     \varphi(x_0, \tau)}\,d\tau < \infty$ controls only the $\lim_{r \to 0}$ value at each fixed
     $\tau$, not the rate of convergence in $r$ uniformly in $\tau \in [0, t]$.
  2. **Gradient-factor substitution (lines 474–479)**: Line 474 bounds the vortex-stretching
     difference by $2 (|\nabla u(\varphi(\alpha, \tau), \tau)| + |\nabla u(\varphi(\beta, \tau),
     \tau)|) |\nabla u(\varphi(\alpha, \tau), \tau) - \nabla u(\varphi(\beta, \tau), \tau)|$,
     and line 479 replaces $|\nabla u(\varphi(\alpha, \tau), \tau)| +
     |\nabla u(\varphi(\beta, \tau), \tau)|$ by $2 |\nabla u(\varphi(\alpha, \tau), \tau)|$. When
     $\nabla u(\varphi(\alpha, \tau), \tau) = 0$ (which is precisely the non-degenerate regime for
     rough log-Hölder vorticity vanishing at $\alpha$ while $|\nabla u(\varphi(\beta, \tau),
     \tau)|$ has exact log-Hölder modulus $(\log(1/r))^{-\gamma}$), the right-hand side of line 479
     vanishes identically even when $|\nabla u(\varphi(\beta, \tau), \tau)| \neq 0$. Retaining the
     full symmetric factor $(\|D_x u(\tau, \varphi(x, \tau))\| +
     \|D_x u(\tau, \varphi(x_0, \tau))\|)$ from line 474 keeps both terms active and preserves
     non-degenerate rough 3D Euler solutions (for which $0 < \gamma < \gamma_1 \le 2\gamma$ holds
     with $[\omega_0]_{(\log(1/s))^{-\gamma}; 0} = 1$).
- **Compiling Lean counterexamples**:
  1. `Papers.arxiv_2104_11484.exists_sup_integral_interchange_counterexample` in
     `Papers/arxiv_2104_11484/Counterexamples.lean` constructs the explicit nonnegative continuous
     family
     $$
     K(\tau, x) = \frac{1}{\|x\|} \max\!\left(0,\, 1 - \left|\frac{\tau}{\|x\|} - 2\right|\right)
     \qquad (x \in \mathbb{R}^3 \setminus \{0\},\; \tau \in [0, 1]),
     $$
     with $K(\tau, 0) = 0$. For every $\tau \in (0, 1]$, $K(\tau, x) = 0$ on $B_{\tau/3}(0)$, so
     $\lim_{r \to 0^+} \sup_{x \in B_r(0) \setminus \{0\}} K(\tau, x) = 0$ identically on $(0, 1]$
     (whose integral over $[0, 1]$ is $0$), while $\int_0^1 K(\tau, x)\,d\tau = 1$ for every
     $0 < \|x\| < 1/3$, giving
     $\lim_{r \to 0^+} \sup_{x \in B_r(0) \setminus \{0\}} \int_0^1 K(\tau, x)\,d\tau = 1 \neq 0$.
  2. `Papers.arxiv_2104_11484.exists_curl_flow_vorr_counterexample` in
     `Papers/arxiv_2104_11484/Counterexamples.lean` constructs, for any $\gamma > 3/2$, a
     prescribed divergence-free $L^1(0, 1; \mathrm{Lip}(\mathbb{R}^3))$ velocity field
     $u(\tau, x) = (x_2, H(\tau, x_0), 0)$ with $u(\tau, \cdot) \in C^1(\mathbb{R}^3)$, vorticity
     $\omega = \nabla \times u$, and Carathéodory particle flow $\varphi$ such that along the
     origin trajectory $\varphi(0, \tau) = 0$ every pointwise factor $[u(\tau)]_{1; 0} = 1$ and
     $[D_x u(\tau)]_{(\log(1/s))^{-\gamma_1}; 0} = 0$ vanishes identically on $[0, 1]$ for every
     $\gamma_1 \in \mathbb{R}$ (in particular every $\gamma_1 > \gamma$), yet the left-hand side of
     `\eqref{vorr}` diverges to $+\infty$:
     $$
     \lim_{r \to 0^+} \sup_{\beta \in B_r(0) \setminus \{0\}}
       \int_0^1 \frac{\|(\omega \cdot \nabla) u(\varphi(\beta, \tau), \tau)
         - (\omega \cdot \nabla) u(\varphi(0, \tau), \tau)\|}{(\log(1 / \|\beta\|))^{-\gamma}}\,d\tau
       = +\infty.
     $$
     (As a prescribed divergence-free kinematic velocity field, $u$ directly refutes proof step
     `\eqref{vorr}` without solving the dynamic 3D Euler vorticity momentum equation.)
- **Amended formalization**: `Papers.arxiv_2104_11484.logHolderCoeff_euler3D_lagrangian_eq`,
  `Papers.arxiv_2104_11484.iSup_logHolderCoeff_euler3D_lagrangian_eq`,
  `Papers.arxiv_2104_11484.logHolderCoeff_euler3D_eq`, and
  `Papers.arxiv_2104_11484.iSup_logHolderCoeff_euler3D_eq` in `Papers/arxiv_2104_11484/Euler3D.lean`
  replace the pointwise integral condition by the explicit local integrable product domination
  hypothesis: there exist $r_0 > 0$ and $g \in L^1([0, t])$ such that for a.e. $\tau \in [0, t]$
  and all $x \in B_{r_0}(x_0) \setminus \{x_0\}$,
  $$
  \frac{(\|D_x u(\tau, \varphi(x, \tau))\| + \|D_x u(\tau, \varphi(x_0, \tau))\|)
        \|D_x u(\tau, \varphi(x, \tau)) - D_x u(\tau, \varphi(x_0, \tau))\|}
       {(\log(1 / \|\varphi(x, \tau) - \varphi(x_0, \tau)\|))^{-\gamma_1}} \le g(\tau),
  $$
  together with $u \in L^1(0, b; \mathrm{Lip}(\mathbb{R}^3))$ ($t \le b < T$). Under these
  hypotheses, $[\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; \varphi(x_0, t)} =
  [\omega_0]_{(\log(1/s))^{-\gamma}; x_0}$ and its global supremum corollary hold, and are verified
  on non-degenerate rough (non-$C^1$) 3D Euler shear flows realizing
  $[\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; \varphi(0, t)} = 1 =
  \sup_x [\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; x}$ in `exists_logHolder_euler3D_witness`
  (`Papers/arxiv_2104_11484/Witnesses.lean`).

### 2. Minor typographical notes in Theorem 1.3 and its proof

For completeness, the following minor typographical slips appear in the compiled LaTeX of Theorem
1.3 (`main.tex`) and are resolved silently in the formalization
according to the intended mathematical statements:

- Lines 356 and 360–361 write $\forall x_0 \in \mathbb{R}^n$ and $\sup_{x \in \mathbb{R}^n}$ for
  the 3D Euler equations on $\mathbb{R}^3$, and quantify $\forall x_0$ in `\eqref{th2aaa}` even
  though the integral hypothesis on line 351 is stated for a fixed $x_0$. In `Euler3D.lean`,
  `logHolderCoeff_euler3D_lagrangian_eq` and `logHolderCoeff_euler3D_eq` are stated pointwise for
  a given $x_0 \in \mathbb{R}^3$, while `iSup_logHolderCoeff_euler3D_lagrangian_eq` and
  `iSup_logHolderCoeff_euler3D_eq` assume the domination hypothesis for every $x_0 \in \mathbb{R}^3$.
- Line 481 writes $\varphi(\alpha, s) - \varphi(\beta, \tau)$ in the denominator (for
  $\varphi(\alpha, \tau) - \varphi(\beta, \tau)$), line 482 writes $[u(t)]_{1; \varphi(\alpha, \tau)}$
  (for $[u(\tau)]_{1; \varphi(\alpha, \tau)}$), and line 487 writes
  $[\omega(t)]_{(\log(1/s))^{-\gamma_1}; \varphi(\alpha, \tau)}$ (for
  $[\omega(t)]_{(\log(1/s))^{-\gamma}; \varphi(\alpha, t)}$).

## Source & Attribution

- **Title**: *Preservation of log-Hölder coefficients of the vorticity in the transport equation*
- **Author(s)**: Dongho Chae and In-Jee Jeong
- **Copyright**: Copyright © 2023 Dongho Chae, In-Jee Jeong (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2104.11484](https://arxiv.org/abs/2104.11484) (`arXiv:2104.11484`, staged compiled source `main.tex`; published in *Journal of Differential Equations*, 2023, DOI: [https://doi.org/10.1016/j.jde.2022.11.017](https://doi.org/10.1016/j.jde.2022.11.017))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint is licensed as-is without warranties of any kind; see Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2104_11484.lean`, `Papers/arxiv_2104_11484/*.lean`) and companion documents (`README.md`) are an AI-generated formalization adapted from the source preprint, translating its definitions, theorems, and proofs into Lean 4 (with Theorem 1.3 formalized under the repaired local integrable product domination hypothesis documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Root module**: `Papers/arxiv_2104_11484.lean` (`Papers.arxiv_2104_11484`)
- **Formalized results**:
  - Pointwise modulus-of-continuity, $\beta$-Hölder, and log-Hölder coefficients and their bi-Lipschitz invariance (`PaperLib.Analysis.Holder.PointwiseModulus`).
  - **Theorem 1.1 (`\eqref{th2aa}`, `\eqref{th2b}`)**: Particle trajectory flow `particleFlow`, global flow bijection `particleFlowEquiv`, two-sided $L^1$-Grönwall bi-Lipschitz estimates `\eqref{key}`, characteristic constancy for singular-locus PDE solutions (`IsTransportSolutionOn`, continuous everywhere and $C^1$ off a singular set $S$ with dense regular trajectories), pointwise log-Hölder preservation along trajectories, and spatial supremum conservation (for both Lagrangian and singular-locus PDE solutions on $\mathbb{R}^n$).
  - **Corollary 1.2 (`\eqref{th2}`)**: Pointwise log-Hölder preservation and spatial supremum conservation for 2D incompressible Euler vorticity solutions `(E)`, formalized both directly for Lagrangian solutions (`IsLagrangianEuler2DVorticityOn`, requiring no $C^1$ regularity on $\omega$) and for singular-locus PDE solutions (`IsEuler2DVorticityOn`).
  - **Remark 1.1 (`\eqref{th1}`)**: Two-sided exponential bounds for pointwise $\beta$-Hölder coefficients along trajectories, both globally via $\int_0^t L(s)\,ds$ and locally via $\int_0^t \|D_x u(s, \varphi(x_0, s))\|\,ds$ for velocity fields with jointly continuous spatial Jacobian (for general transport and both Lagrangian and singular-locus PDE 2D Euler solutions).
  - **Remark 1.3**: Explicit dichotomy for $\int_\varepsilon^{e^{-1}} r^{-1} (\log(1/r))^{-\gamma}\,dr$ (diverging to $+\infty$ for $\gamma \le 1$, converging to $(\gamma - 1)^{-1}$ with Lebesgue integrability on $(0, e^{-1}]$ for $\gamma > 1$), together with odd-odd 2D symmetry origin and open first-quadrant flow invariance, persistence of first-quadrant $(\log(1/\|x\|))^{-\gamma}$ vorticity lower bounds near $0$, and divergence / non-integrability of the 2D first-quadrant Biot–Savart gradient integral $\int_{(\mathbb{R}_+)^2 \cap B_{r_1}(0)} (y_0 y_1 / \|y\|^4)\omega(y, t)\,dy$ for $0 < \gamma \le 1$.
  - **Theorem 1.3 (`\eqref{eq:3D-Euler}`, `\eqref{th2aaa}`)**: Lagrangian Duhamel representation for 3D Euler vorticity (for both `IsLagrangianEuler3DVorticityOn` and `IsEuler3DVorticityOn`), the sharp curl-to-gradient bound $\|\nabla \times v(x)\| \le 2 \|D v(x)\|$ and vortex-stretching difference estimate, and preservation of pointwise log-Hölder coefficients and their spatial supremum under $u \in L^1(0, b; \mathrm{Lip}(\mathbb{R}^3))$ and the repaired local integrable product domination hypothesis (documented with compiling counterexamples in `## Formalization Notes`).
  - **Non-degenerate rough Euler witnesses, curl sharpness, and 3D vortex-stretching sharpness**: Explicit rough (non-differentiable at $0$) stationary 2D and 3D Euler shear-flow witnesses realizing exact nontrivial coefficients $[\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; \varphi(0, t)} = 1 = \sup_x [\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; x}$ (for all $\gamma > 0$ in 2D and all $0 < \gamma < \gamma_1 \le 2\gamma$ in 3D) and $[\omega(\cdot, t)]_{\beta; \varphi(0, t)} = 1$ (for all $\beta \in (0, 1)$ in 2D); sharpness of the curl constant $2$; and an explicit 2.5D hyperbolic-strain 3D Euler solution (`exists_euler3D_logHolder_growth_witness`) showing that $u \in L^1(0, 1; \mathrm{Lip}(\mathbb{R}^3))$ alone permits exponential growth $[\omega(\cdot, t)]_{(\log(1/s))^{-\gamma}; \varphi(0, t)} = e^t$.
- **Literature commentary**: Remarks 1.2 and 2.1 provide qualitative comparisons with external 2D Euler vorticity-growth literature (Kiselev–Šverák, Zlatoš) without stating standalone theorems.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, `\eqref{co1a}`, `\eqref{co1}` (lines 249–268) | `PaperLib/Analysis/Holder/PointwiseModulus.lean` | `Metric.ballModulusSup`, `Metric.modulusCoeff`, `Metric.holderCoeff`, `Metric.logHolderModulus`, `Metric.logHolderCoeff`, `Metric.logHolderCoeff_comp_eq`, `Metric.logHolderCoeff_comp_equiv_eq`, `Metric.holderCoeff_comp_bounds`, `Metric.logHolderCoeff_logHolderModulus_dist_eq_one` |
| Sec. 1 & 2, `\eqref{particle}`, `\eqref{key}` (lines 269–274, 369–397) | `Papers/arxiv_2104_11484/Transport.lean` | `Papers.arxiv_2104_11484.particleFlow`, `Papers.arxiv_2104_11484.particleFlowEquiv`, `Papers.arxiv_2104_11484.particleFlow_biLipschitz_bounds`, `Papers.arxiv_2104_11484.continuous_particleFlow_left`, `Papers.arxiv_2104_11484.continuousOn_particleFlow_uncurry` |
| Sec. 1 & 2, `\eqref{tr}`, Thm. 1.1 (`\eqref{th2aa}`, `\eqref{th2b}`, lines 278–291, 367–433) | `Papers/arxiv_2104_11484/Transport.lean` | `Papers.arxiv_2104_11484.IsTransportSolutionOn`, `Papers.arxiv_2104_11484.eq_initial_along_particleFlow`, `Papers.arxiv_2104_11484.logHolderCoeff_transport_lagrangian_eq`, `Papers.arxiv_2104_11484.iSup_logHolderCoeff_transport_lagrangian_eq`, `Papers.arxiv_2104_11484.logHolderCoeff_transport_eq`, `Papers.arxiv_2104_11484.iSup_logHolderCoeff_transport_eq` |
| Sec. 1, `(E)`, Cor. 1.2 (`\eqref{th2}`, lines 296–313) | `Papers/arxiv_2104_11484/Transport.lean` | `Papers.arxiv_2104_11484.IsLagrangianEuler2DVorticityOn`, `Papers.arxiv_2104_11484.IsEuler2DVorticityOn`, `Papers.arxiv_2104_11484.IsEuler2DVorticityOn.toLagrangian`, `Papers.arxiv_2104_11484.logHolderCoeff_euler2D_lagrangian_eq`, `Papers.arxiv_2104_11484.iSup_logHolderCoeff_euler2D_lagrangian_eq`, `Papers.arxiv_2104_11484.logHolderCoeff_euler2D_eq`, `Papers.arxiv_2104_11484.iSup_logHolderCoeff_euler2D_eq` |
| Sec. 1, Remark 1.1 (`\eqref{th1}`, lines 317–322) | `Papers/arxiv_2104_11484/Transport.lean` | `Papers.arxiv_2104_11484.holderCoeff_transport_bounds`, `Papers.arxiv_2104_11484.holderCoeff_transport_local_bounds`, `Papers.arxiv_2104_11484.holderCoeff_euler2D_lagrangian_bounds`, `Papers.arxiv_2104_11484.holderCoeff_euler2D_lagrangian_local_bounds`, `Papers.arxiv_2104_11484.holderCoeff_euler2D_bounds`, `Papers.arxiv_2104_11484.holderCoeff_euler2D_local_bounds` |
| Sec. 1, Remark 1.3 (lines 329–337) | `Papers/arxiv_2104_11484/Counterexamples.lean`, `Papers/arxiv_2104_11484/Remark13.lean` | `Papers.arxiv_2104_11484.tendsto_integral_inv_mul_log_rpow_atTop`, `Papers.arxiv_2104_11484.tendsto_integral_inv_mul_log_rpow_nhdsGT`, `Papers.arxiv_2104_11484.integrableOn_inv_mul_log_rpow`, `Papers.arxiv_2104_11484.particleFlow_zero_of_axis_vanishing`, `Papers.arxiv_2104_11484.particleFlow_firstQuadrant_invariance`, `Papers.arxiv_2104_11484.logHolder_lower_bound_preserved_firstQuadrant`, `Papers.arxiv_2104_11484.lintegral_biotSavart_firstQuadrant_eq_top`, `Papers.arxiv_2104_11484.not_integrableOn_biotSavart_firstQuadrant`, `Papers.arxiv_2104_11484.not_integrableOn_biotSavart_euler2D_odd_odd` |
| Sec. 1 & 2, Thm. 1.3 (`\eqref{eq:3D-Euler}`, `\eqref{th2aaa}`, `\eqref{pr201}`, `\eqref{vorr}`, lines 341–363, 450–489) | `Papers/arxiv_2104_11484/Euler3D.lean` | `Papers.arxiv_2104_11484.IsLagrangianEuler3DVorticityOn`, `Papers.arxiv_2104_11484.IsEuler3DVorticityOn`, `Papers.arxiv_2104_11484.vorticity3D_along_particleFlow_eq`, `Papers.arxiv_2104_11484.IsEuler3DVorticityOn.toLagrangian`, `Papers.arxiv_2104_11484.norm_spatialCurl_le_two_mul_norm_fderiv`, `Papers.arxiv_2104_11484.norm_vortexStretching_sub_le`, `Papers.arxiv_2104_11484.tendsto_logHolderModulus_ratio_zero_of_lt`, `Papers.arxiv_2104_11484.logHolderCoeff_euler3D_lagrangian_eq`, `Papers.arxiv_2104_11484.iSup_logHolderCoeff_euler3D_lagrangian_eq`, `Papers.arxiv_2104_11484.logHolderCoeff_euler3D_eq`, `Papers.arxiv_2104_11484.iSup_logHolderCoeff_euler3D_eq` |
| Rough intended-domain Euler witnesses, curl sharpness & 3D stretching sharpness | `Papers/arxiv_2104_11484/Witnesses.lean`, `Papers/arxiv_2104_11484/Remark13.lean` | `Papers.arxiv_2104_11484.exists_logHolder_euler2D_witness`, `Papers.arxiv_2104_11484.exists_holder_euler2D_witness`, `Papers.arxiv_2104_11484.exists_logHolder_euler3D_witness`, `Papers.arxiv_2104_11484.norm_spatialCurl_rigidRotation_eq_two`, `Papers.arxiv_2104_11484.exists_euler3D_logHolder_growth_witness` |
| Sec. 2, `\eqref{vorr}` counterexamples (lines 477–484) | `Papers/arxiv_2104_11484/Counterexamples.lean` | `Papers.arxiv_2104_11484.exists_sup_integral_interchange_counterexample`, `Papers.arxiv_2104_11484.exists_curl_flow_vorr_counterexample` |

## Module Structure

- `PaperLib/Analysis/Holder/PointwiseModulus.lean`: General reusable pointwise modulus-of-continuity, Hölder, and log-Hölder coefficient theory and bi-Lipschitz invariance on metric spaces.
- `Papers/arxiv_2104_11484/Transport.lean`: Particle trajectory flows, $L^1$-Grönwall bi-Lipschitz estimates, Theorem 1.1, Corollary 1.2, and Remark 1.1.
- `Papers/arxiv_2104_11484/Euler3D.lean`: 3D incompressible Euler vorticity system, curl-to-gradient and vortex-stretching bounds, and Theorem 1.3.
- `Papers/arxiv_2104_11484/Witnesses.lean`: Rough (non-$C^1$) 2D and 3D Euler shear-flow witnesses realizing exact nontrivial log-Hölder and $\beta$-Hölder coefficients (`= 1`), plus sharpness of the curl constant $2$.
- `Papers/arxiv_2104_11484/Counterexamples.lean`: Remark 1.3 radial integral dichotomy and the `\eqref{vorr}` limit–integral interchange counterexamples.
- `Papers/arxiv_2104_11484/Remark13.lean`: Remark 1.3 odd-odd 2D symmetry flow invariance, first-quadrant Biot–Savart gradient integral divergence, and the 2.5D hyperbolic-strain 3D Euler vortex-stretching sharpness witness.
- `Papers/arxiv_2104_11484.lean`: Root module exporting all paper modules.

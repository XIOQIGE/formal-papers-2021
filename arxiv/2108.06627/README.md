# A simple third order compact finite element method for 1D BVP (`arXiv:2108.06627v1`)

Lean 4 formalization of Baiying Dong and Zhilin Li, *A simple third order compact finite element method for 1D BVP* (`arXiv:2108.06627v1`).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified in the compiled LaTeX source `Third_order_1D_FEM_v1.tex` (`arXiv:2108.06627v1`, Baiying Dong and Zhilin Li, *A simple third order compact finite element method for 1D BVP*), together with compiling counterexamples in [`PosteriorAndExamples.lean`](Papers/arxiv_2108_06627/PosteriorAndExamples.lean) and the sharp formulations proved in this formalization.

---

### 1. Global Mesh Parameter $h$ in the Hat Basis Formula on Non-Uniform Meshes (Section 2, lines 180–185)

- **Source location**: `Third_order_1D_FEM_v1.tex`, Section 2, lines 180–185 (following the general non-uniform mesh $x_l = x_0 < x_1 < \dots < x_n = x_r$ with $h = \max_{1 \le i \le n} |x_{i+1} - x_i|$ on lines 158–161):
  $$\phi_i(x) = \begin{cases} \dfrac{x - x_{i-1}}{h} & \text{if } x_{i-1} \le x < x_i, \\ \dfrac{x_{i+1} - x}{h} & \text{if } x_i \le x < x_{i+1}, \\ 0 & \text{otherwise.} \end{cases}$$
- **Note**: On a general non-uniform mesh where $x_i - x_{i-1} < h$ or $x_{i+1} - x_i < h$, dividing by the global maximum mesh size $h$ rather than the local cell widths $x_i - x_{i-1}$ and $x_{i+1} - x_i$ leaves $\lim_{x \to x_i^-} \phi_i(x) = (x_i - x_{i-1})/h < 1$ and $\lim_{x \to x_i^+} \phi_i(x) = (x_{i+1} - x_i)/h < 1$, breaking continuity across $x_i$, the Kronecker delta property $\phi_i(x_i) = 1$, and the partition-of-unity identity $\sum_i \phi_i(x) = 1$.
- **Compiling counterexample**: [`erratum_section2_global_h_hat_not_continuous`](Papers/arxiv_2108_06627/PosteriorAndExamples.lean) verifies on the non-uniform two-cell mesh $0 = x_0 < x_1 = 1/4 < x_2 = 1$ ($h = 3/4$) that $\lim_{x \to (1/4)^-} \phi_1^{\mathrm{raw}}(x) = 1/3 \neq 1 = \phi_1^{\mathrm{raw}}(1/4)$.
- **Formalization**: [`Interpolation.lean`](Papers/arxiv_2108_06627/Interpolation.lean) and [`ClassicalFEM.lean`](Papers/arxiv_2108_06627/ClassicalFEM.lean) use the standard piecewise linear hat functions `FiniteElement.globalHatBasis mesh i.succ.castSucc` with local cell denominators $x_i - x_{i-1}$ on $[x_{i-1}, x_i]$ and $x_{i+1} - x_i$ on $[x_i, x_{i+1}]$, valid on arbitrary strict interval subdivisions.

---

### 2. Regularity Hypothesis $f \in L^2(x_l, x_r)$ vs. $f \in H^1(x_l, x_r)$ in Theorem 1 (Section 3, line 238)

- **Source location**: `Third_order_1D_FEM_v1.tex`, Section 3, Theorem 1, lines 237–245:
  > Let $u(x) \in H^2(x_l, x_r)$, $f(x) \in L^2(x_l, x_r)$, and $u_h(x)$ be the finite element solution obtained using the $P_1$ finite element space, then $u_h^{\mathrm{new}}(x) = u_h(x) - \frac{1}{2\beta}(x - x_k)(x - x_{k+1}) f(x)$, $x_k < x < x_{k+1}$, is a third order approximation to the true solution $u(x)$ and we have the following error estimates $\|u - u_h^{\mathrm{new}}\|_{L^2} \le C h^3$, $\|u - u_h^{\mathrm{new}}\|_{H^1} \le C h^2$, $\|u - u_h^{\mathrm{new}}\|_e \le C h^2$.
- **Note**: Under $u \in H^2(x_l, x_r)$ and $f \in L^2(x_l, x_r)$ alone:
  1. Because $f \in L^2(x_l, x_r)$ need not admit a continuous or weakly differentiable representative, the pointwise bubble correction $-\frac{1}{2\beta}(x - x_k)(x - x_{k+1}) f(x)$ need not lie in $H^1_0(x_l, x_r)$, leaving $\|u - u_h^{\mathrm{new}}\|_{H^1}$ and $\|u - u_h^{\mathrm{new}}\|_e$ undefined.
  2. Achieving $O(h^3)$ $L^2$ and $O(h^2)$ $H^1$/energy convergence requires $u \in H^3(x_l, x_r)$ and $f = -\beta u'' \in H^1(x_l, x_r)$, matching the exact regularity hypotheses stated in Section 4 Theorem 2 (line 276).
- **Compiling counterexample**: [`erratum_section3_raw_l2_source_not_continuous`](Papers/arxiv_2108_06627/PosteriorAndExamples.lean) shows that on $(0, 1)$ with $\beta = 1$, $q = 0$, the single-cell mesh $0 < 1$ ($u_h \equiv 0$), and the step source $f = \mathbf{1}_{(0, 1/2)} \in L^2(0, 1)$, the raw formula $u_h^{\mathrm{raw}}(x) = -\frac{1}{2}x(x-1)f(x)$ has left limit $1/8$ and right limit $0$ at $x = 1/2$ ($1/8 \neq 0$), so $u_h^{\mathrm{raw}} \notin H^1(0, 1)$.
- **Formalization**: [`const_coeff_posterior_third_order_convergence`](Papers/arxiv_2108_06627/PosteriorAndExamples.lean) assumes $f \in H^1(x_l, x_r)$ (`F : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2` with `W1p.value F =ᵐ[...] f`) and $u \in H^3(x_l, x_r)$ (`u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3`), recovering the exact $O(h^3)$ $L^2$, $O(h^2)$ $H^1$/energy, and nodal exactness conclusions.

---

### 3. Inhomogeneous Source Term Inside the Basis Functions $\phi_i^{\mathrm{new}}$ (Section 4, lines 284–291)

- **Source location**: `Third_order_1D_FEM_v1.tex`, Section 4, lines 284–292:
  $$\phi_i^{\mathrm{new}}(x) = \phi_i(x) - \frac{1}{2}\frac{\beta'(x)}{\beta(x)}(x - x_k)(x - x_{k+1})\phi_i'(x) + \frac{1}{2}\frac{q(x)}{\beta(x)}(x - x_k)(x - x_{k+1})\phi_i(x) - \frac{1}{2}\frac{f(x)}{\beta(x)}(x - x_k)(x - x_{k+1}),$$
  followed by $V_h^{\mathrm{new}} = \left\{ v_h^{\mathrm{new}}(x) = \sum_{j=1}^M c_j \phi_j^{\mathrm{new}}(x),\; c_j \in \mathcal{R} \right\}$.
- **Note**: Because the final term $\psi_f(x) = -\frac{1}{2}\frac{f(x)}{\beta(x)}(x - x_k)(x - x_{k+1})$ is independent of $\phi_i$, any linear combination $\sum_{j=1}^M c_j \phi_j^{\mathrm{new}} = \sum_{j=1}^M c_j \tilde{\phi}_j + \left(\sum_{j=1}^M c_j\right) \psi_f$ scales the source bubble $\psi_f$ by $\sum_{j=1}^M c_j$ rather than $1$. Consequently, whenever $f \not\equiv 0$, $V_h^{\mathrm{new}} = \mathrm{span}\{\phi_j^{\mathrm{new}}\}$ fails to represent the affine solution ansatz $\psi_f + \sum_{j=1}^M c_j \tilde{\phi}_j$ from Section 4 (lines 269–272) for general coefficients—in particular, $\psi_f$ itself has zero nodal values ($c_j = 0$ for all $j$) yet $\psi_f \notin V_h^{\mathrm{new}}$.
- **Compiling counterexample**: [`erratum_section4_inhomogeneous_basis_not_linear`](Papers/arxiv_2108_06627/PosteriorAndExamples.lean) verifies on $(0, 1)$ with $\beta = 1$, $q = 0$, $f = 1$, and uniform two-cell mesh $0 < 1/2 < 1$ that $c \cdot \phi_1^{\mathrm{new}} = c \cdot \tilde{\phi}_1 + c \cdot \psi_f$, $\psi_f(1/4) = 1/32 \neq 0$, and $c \cdot \phi_1^{\mathrm{new}} \neq \psi_f$ for every $c \in \mathbb{R}$.
- **Formalization**: [`CompactMethod.lean`](Papers/arxiv_2108_06627/CompactMethod.lean) separates the homogeneous modified basis functions `modifiedHatBasisFun` (spanning the $N$-dimensional linear subspace `modifiedDirichletSubmodule` $V_h^{\mathrm{new}} \subset H^1_0(x_l, x_r)$) from the fixed source bubble `sourceBubbleH10` $\psi_f \in H^1_0(x_l, x_r)$, and defines `compactFemSol` $u_h^{\mathrm{new}} = \psi_f + \tilde{u}_h \in \psi_f + V_h^{\mathrm{new}}$ in exact agreement with the Section 4 ansatz (lines 269–272) and Theorem 2 (`compact_fem_third_order_convergence` in [`CompactConvergence.lean`](Papers/arxiv_2108_06627/CompactConvergence.lean)).

## Source & Attribution

- **Title**: *A simple third order compact finite element method for 1D BVP*
- **Author(s)**: Baiying Dong, Zhilin Li
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2108.06627 (`arXiv:2108.06627v1`); arXiv math.NA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All compiled mathematical results, constructions, convergence theorems, and analytical test problems in `Third_order_1D_FEM_v1.tex` (`arXiv:2108.06627v1`, Sections 1–5) are formalized and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2108_06627`:

- **Section 1 (Sturm–Liouville BVP & Well-Posedness)**: Weak formulation of $-(\beta(x)u'(x))' + q(x)u(x) = f(x)$ on $(x_l, x_r)$ with homogeneous Dirichlet boundary conditions $u(x_l) = u(x_r) = 0$ under $\beta \in L^\infty(x_l, x_r)$, $\beta(x) \ge \beta_0 > 0$, $q \in L^\infty(x_l, x_r)$, $q(x) \ge 0$, and $f \in L^2(x_l, x_r)$, proved well-posed in $H^1_0(x_l, x_r)$ with $H^2(x_l, x_r)$ elliptic regularity (`existsUnique_isSturmLiouvilleWeakSol`, `exists_wkp_two_of_isSturmLiouvilleWeakSol`).
- **Section 2 (Classical $P^1$ Finite Element Method)**: Piecewise linear Galerkin FEM on arbitrary strict interval subdivisions $x_l = x_0 < x_1 < \dots < x_{N+1} = x_r$, tridiagonal symmetric positive-definite stiffness matrix $A U = F$, Céa's lemma in the energy/$H^1$ norms, and Aubin–Nitsche $O(h^2)$ $L^2$ and $O(h)$ $H^1$ convergence (`p1GalerkinSol_convergence`).
- **Section 3 (Constant-Coefficient A Posteriori Method — Theorem 1)**: When $\beta(x) = \beta_0 > 0$ is constant and $q(x) = 0$, nodal exactness $u_h(x_j) = u(x_j)$ of the classical $P^1$ Galerkin solution (`intervalRepresentativeL_p1GalerkinSol_node_of_const_coeff`), the bubble-corrected solution $u_h^{\mathrm{new}} = u_h + \psi_f$ (`constCoeffPosteriorSol`), preservation of exact nodal values (`intervalRepresentativeL_constCoeffPosteriorSol_node`), and optimal $O(h^3)$ $L^2$ and $O(h^2)$ $H^1$/energy convergence (`const_coeff_posterior_third_order_convergence`).
- **Section 4 (Variable-Coefficient Compact FEM — Theorem 2 & Remark 1)**: Compactly supported modified basis functions $\tilde{\phi}_i$ (`modifiedHatBasisFun`), $N$-dimensional homogeneous trial subspace $V_h^{\mathrm{new}}$ (`modifiedDirichletSubmodule`), tridiagonal stiffness matrix (`modifiedStiffnessMatrix_eq_zero_of_far`), source bubble $\psi_f$ (`sourceBubbleH10`), affine Galerkin solution $u_h^{\mathrm{new}} = \psi_f + \tilde{u}_h$ (`compactFemSol`), exact coincidence with the Section 3 a posteriori solution when $\beta \equiv \beta_0$ and $q \equiv 0$ (`constCoeffPosteriorSol_eq_compactFemSol`), and optimal $O(h^3)$ $L^2$ and $O(h^2)$ $H^1$/energy error bounds (`compact_fem_third_order_convergence`).
- **Section 5 (Numerical Test Problems — Examples 5.1 & 5.2)**: Joint intended-domain witnesses proving that all standing and theorem hypotheses hold simultaneously for Example 5.1 ($u(x) = \sin(kx)$, $\beta = 1$, $q = 0$, $k = m\pi$, $m \in \mathbb{Z} \setminus \{0\}$, covering $k = 5\pi$ and $k = 50\pi$ in Tables 1–2) and Example 5.2 ($u(x) = \sin(k_1 x)\cos(k_2 x)$, $\beta(x) = e^x$, $q(x) = x^2$, $k_1 = m_1 \pi$, $m_1 \neq 0$, covering $(5\pi, 0)$, $(50\pi, 0)$, $(5\pi, 5\pi)$, and $(50\pi, 50\pi)$ in Tables 3–6), yielding explicit $O(h^3)$ $L^2$ and $O(h^2)$ $H^1$/energy convergence on uniform meshes (`example_5_1_poisson_sine`, `example_5_2_variable_coeff_sincos`). Floating-point table outputs in Tables 1–6 are empirical numerical experiment logs and are not duplicated as hardcoded float literals.

Three minor formalization discrepancies in the compiled source TeX (affecting non-uniform mesh denominators in Section 2, the regularity hypothesis $f \in H^1(x_l, x_r)$ in Theorem 1, and separating the inhomogeneous source bubble from the homogeneous basis functions in Section 4) are documented with compiling Lean counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`IntervalBridges.lean`](Papers/arxiv_2108_06627/IntervalBridges.lean) | Bridges between $C^k([x_l, x_r])$ and Sobolev spaces $H^1, H^1_0, H^2, H^3$, product/quotient rules, and $H^3$ trace bounds |
| [`SturmLiouville.lean`](Papers/arxiv_2108_06627/SturmLiouville.lean) | Sturm–Liouville bilinear form, energy norm, coercivity, Lax–Milgram existence/uniqueness, and $H^2$ regularity |
| [`Interpolation.lean`](Papers/arxiv_2108_06627/Interpolation.lean) | Strict interval subdivisions, cellwise $P^1$ hat basis identities, quadratic cell bubbles, and $P^1$/bubble interpolation estimates |
| [`ClassicalFEM.lean`](Papers/arxiv_2108_06627/ClassicalFEM.lean) | Classical $P^1$ Galerkin FEM, tridiagonal SPD linear system $A U = F$, Céa's lemma, and Aubin–Nitsche $L^2$/$H^1$ bounds |
| [`CompactMethod.lean`](Papers/arxiv_2108_06627/CompactMethod.lean) | Modified compact basis functions, homogeneous subspace $V_h^{\mathrm{new}}$, tridiagonal sparsity, source bubble $\psi_f$, and compact Galerkin solution |
| [`CompactInterpolation.lean`](Papers/arxiv_2108_06627/CompactInterpolation.lean) | Compact comparison interpolant $v_h^{\mathrm{new}} \in \psi_f + V_h^{\mathrm{new}}$ and $O(h^3)$ $L^2$ / $O(h^2)$ $H^1$ approximation bounds |
| [`CompactConvergence.lean`](Papers/arxiv_2108_06627/CompactConvergence.lean) | Affine Galerkin Céa bound and Theorem 2 variable-coefficient third-order $L^2$ / second-order $H^1$ convergence |
| [`PosteriorAndExamples.lean`](Papers/arxiv_2108_06627/PosteriorAndExamples.lean) | Constant-coefficient nodal exactness, Theorem 1 a posteriori convergence, Remark 1 equivalence, Examples 5.1–5.2, and formalization notes counterexamples |

# Generalized Nonlocal Robin Laplacian on Arbitrary Domains (`arXiv:2105.05169v1`)

Lean 4 formalization of **Nouhayla Ait Oussaid, Khalid Akhlil, Sultana Ben Aadi, and Mourad El Ouali**, *Generalized Nonlocal Robin Laplacian on Arbitrary Domains*, `arXiv:2105.05169v1` (*Archiv der Mathematik* **117** (2021), 419–430, DOI: `10.1007/s00013-021-01663-4`), exported by `Papers/arxiv_2105_05169.lean` in `namespace Papers.arxiv_2105_05169`.

## Formalization Notes

Source paper: Nouhayla Ait Oussaid, Khalid Akhlil, Sultana Ben Aadi, and Mourad El Ouali, *Generalized Nonlocal Robin Laplacian on Arbitrary Domains*, `arXiv:2105.05169v1` (`main.tex`).

All disproof counterexamples and sharp amended theorems below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2105_05169`.

### 1. Proposition 3.4 (`main.tex:282–288`, `arXiv:2105.05169v1`)

- **Statement in `main.tex:282–288`**: Assert that if $\kappa(B(z, r) \cap \partial\Omega) = \infty$ or $\hat{\theta}(B(z, r) \cap \partial\Omega) = \infty$ for all $z \in \partial\Omega$ and $r > 0$, then $\mathcal{E}_{\kappa,\theta}$ is closable on $L^2(\Omega)$ and its closure is the Dirichlet Laplacian form on $H^1_0(\Omega)$.
- **Note**:
  1. When $\kappa = 0$, $\hat{\theta}$ can be locally infinite everywhere on $\partial\Omega$ while charging a polar singleton (e.g., an infinite-mass symmetric atom at antipodal boundary points of the planar unit disk $\Omega = B(0, 1) \subset \mathbb{R}^2$, plus a positive countably supported term on a dense sequence so $\hat{\theta}$ is infinite on every nonempty open arc), in which case $\mathcal{E}_{0,\theta}$ is **not** closable.
  2. Even when $\kappa = 0$ and $\theta$ is admissible and locally infinite everywhere on $\partial\Omega$, the jump $(u(x) - u(y))^2$ vanishes identically on constant functions, so $1 \in E$ has $\mathcal{E}_{0,\theta}(1, 1) = 0$ while $1 \notin H^1_0(\Omega)$ on bounded domains; thus the closure cannot equal the Dirichlet form $\mathcal{E}_D$.
- **Lean disproof & adjusted formulation**:
  - Disproof & non-vacuity: `Papers.arxiv_2105_05169.proposition_3_4_hatTheta_counterexample`, `Papers.arxiv_2105_05169.proposition_3_4_hatTheta_counterexample_nonvacuous` (`ClosabilityExamples.lean`).
  - Adjusted formulation (under `IsLocallyInfiniteEverywhere κ` for an arbitrary Borel measure $\theta$ on `OffDiagBoundary Ω`, with no polar-vanishing or admissibility requirement on $\theta$): `Papers.arxiv_2105_05169.proposition_3_4_isClosable_of_locallyInfinite_kappa`, `Papers.arxiv_2105_05169.proposition_3_4_closure_eq_dirichlet` (`ClosabilityExamples.lean`).

### 2. Theorem 3.6 $(\Leftarrow)$ (`main.tex:345–347`, `arXiv:2105.05169v1`)

- **Statement in `main.tex:345–347`**: States that $\mathcal{E}_{\kappa,\theta}$ is closable if and only if $(\kappa, \theta)$ is admissible in the sense of `main.tex:306–313`, which restricts the zero-measure condition on polar sets to Borel subsets $A \subseteq \Gamma_{\kappa,\theta}$ (the locally finite locus of $\kappa$ and $\hat{\theta}$), relying on Proposition 3.4 outside $\Gamma_{\kappa,\theta}$ (`main.tex:350`).
- **Note**: On $\Omega = B(0, 1) \subset \mathbb{R}^2$, taking $\kappa = 0$ and $\theta$ as in the Proposition 3.4 counterexample yields $\Gamma_{0,\theta} = \emptyset$, so $(\kappa, \theta)$ satisfies $\Gamma_{\kappa,\theta}$-admissibility (`IsAdmissibleOnGamma`) vacuously while $\mathcal{E}_{0,\theta}$ fails to be closable.
- **Lean disproof & adjusted formulation**:
  - Disproof & non-vacuity: `Papers.arxiv_2105_05169.theorem_3_6_converse_gamma_counterexample`, `Papers.arxiv_2105_05169.theorem_3_6_converse_gamma_counterexample_nonvacuous` (`Closability.lean`).
  - Unconditional $(\Rightarrow)$ direction on $\Gamma_{\kappa,\theta}$: `Papers.arxiv_2105_05169.theorem_3_6_isAdmissibleOnGamma_of_closable` (`Closability.lean`).
  - Sharp locally-finite equivalence (when $\kappa$ and $\hat{\theta}$ are locally finite on $\partial\Omega$, so $\Gamma_{\kappa,\theta} = \partial\Omega$, matching Theorem 3.7): `Papers.arxiv_2105_05169.theorem_3_6_isClosable_iff_admissible`, `Papers.arxiv_2105_05169.theorem_3_6_isClosable_iff_admissibleOnGamma` (`Closability.lean`).

### 3. Theorem 3.7 Jump Prefactor & Local-Finiteness Hypotheses (`main.tex:429–440` vs. `main.tex:251`, `arXiv:2105.05169v1`)

- **Statement in `main.tex:429–440`**: Writes $\frac{1}{2}\int_{\partial\Omega\times\partial\Omega\setminus d} (\tilde{u}(x) - \tilde{u}(y))(\tilde{v}(x) - \tilde{v}(y))\,d\theta(x, y)$ for the closure $\overline{\mathcal{E}}_{\kappa,\theta}(u, v)$, whereas the pre-form $\mathcal{E}_{\kappa,\theta}(u, v)$ in `main.tex:251` is defined with prefactor $1$ (and without $\frac{1}{2}$ in Example 3.1, Theorem 5.3, and `main.tex:709`).
- **Note**: Because the closure of a closable form must agree with the pre-form on $E$, the $\frac{1}{2}$-weighted expression cannot extend $\mathcal{E}_{\kappa,\theta}$ whenever $\int (u(x) - u(y))^2\,d\theta \ne 0$.
- **Lean disproof & adjusted formulation**:
  - Disproof on $E$: `Papers.arxiv_2105_05169.theorem_3_7_half_factor_counterexample` (`Closure.lean`).
  - Sharp closure identification (with prefactor $1$ matching `main.tex:251`): `Papers.arxiv_2105_05169.theorem_3_7_closure_eq_nonlocalRobinClosedForm` (`Closure.lean`). In addition to admissibility, this theorem assumes `[IsLocallyFiniteMeasure κ]` and `[IsLocallyFiniteMeasure (hatTheta θ)]` on the bounded open set $\Omega$ (which forces $\theta$ to be finite on `OffDiagBoundary Ω`, narrower than an arbitrary Radon measure $\theta$ on $\partial\Omega \times \partial\Omega \setminus d$ in `main.tex:430`).

### 4. Theorem 5.2 $(\Rightarrow)$ (`main.tex:562–565`, `arXiv:2105.05169v1`)

- **Statement in `main.tex:562–565`**: States $e^{t\Delta_{\kappa,\theta}} \le e^{t\Delta_N}$ if and only if $\theta = 0$, without requiring local finiteness of $\kappa$.
- **Note**: On the 1D interval $\Omega = (-1, 1) \subset \mathbb{R}^1$ (where boundary singletons $\{-1\}, \{1\}$ have positive relative capacity), setting $\kappa = \infty \cdot \mathrm{count}$ on $\partial\Omega$ and $\theta = \frac{1}{2}(\delta_{(1,-1)} + \delta_{(-1,1)}) \ne 0$ gives an admissible pair $(\kappa, \theta)$ with $\overline{\mathcal{E}}_{\kappa,\theta} = \mathcal{E}_D$, so $e^{t\Delta_{\kappa,\theta}} = e^{t\Delta_D} \le e^{t\Delta_N}$ holds for all $t \ge 0$ despite $\theta \ne 0$.
- **Lean disproof & adjusted formulation**:
  - Disproof & non-vacuity: `Papers.arxiv_2105_05169.theorem_5_2_infinite_kappa_counterexample`, `Papers.arxiv_2105_05169.theorem_5_2_infinite_kappa_counterexample_nonvacuous` (`MarkovDomination.lean`).
  - Unconditional $(\Leftarrow)$ direction: `Papers.arxiv_2105_05169.theorem_5_2_domination_neumann_of_theta_zero` (`MarkovDomination.lean`).
  - Sharp locally-finite equivalence on bounded $\Omega$ (assuming both `[IsLocallyFiniteMeasure κ]` and `[IsLocallyFiniteMeasure (hatTheta θ)]`): `Papers.arxiv_2105_05169.theorem_5_2_domination_neumann_iff` (`MarkovDomination.lean`).

### 5. Example 6.2 (`main.tex:681–685`, `arXiv:2105.05169v1`)

- **Statement in `main.tex:681–685`**: States that for any admissible pair $(\kappa, \theta)$, $\Delta_{n\kappa, n\theta} \to \Delta_D$ as $n \to \infty$ in the strong resolvent sense.
- **Note**: At the admissible pair $(\kappa, \theta) = (0, 0)$ on $\Omega = B(0, 1) \subset \mathbb{R}^2$, $((n+1)\kappa, (n+1)\theta) = (0, 0)$ for every $n$, so the operators equal the Neumann Laplacian $\Delta_N$ (whose resolvent at $\lambda = 1$ fixes the constant function $1 \notin H^1_0(\Omega)$) and do not converge to $\Delta_D$. More generally, convergence to $\Delta_D$ requires that $\kappa$-a.e. trace vanishing and $\theta$-a.e. jump vanishing force membership in $H^1_0(\Omega)$.
- **Lean disproof & adjusted formulation**:
  - Disproof at $(\kappa, \theta) = (0, 0)$: `Papers.arxiv_2105_05169.example_6_2_zero_counterexample` (`Convergence.lean`).
  - Sharp high-coupling convergence & non-vacuity witness: `Papers.arxiv_2105_05169.enforcesDirichletBoundary_of_isCapacityChargingMeasure`, `Papers.arxiv_2105_05169.example_6_2_tendsto_dirichlet_resolvent`, `Papers.arxiv_2105_05169.example_6_2_tendsto_dirichlet_semigroup`, `Papers.arxiv_2105_05169.example_6_2_nonvacuous_witness` (`Convergence.lean`).

### 6. Example 3.3 $(\Leftarrow)$ (`main.tex:267–269`, `arXiv:2105.05169v1`)

- **Statement in `main.tex:267–269`**: States that for the fractional jump measure $\theta(dx, dy) = |x - y|^{-(N+2s)}\,\kappa(dx)\,\kappa(dy)$, the form $\mathcal{E}_{\kappa,\theta}$ is closable if and only if $\kappa$ is admissible.
- **Note**: The formalization (`Papers.arxiv_2105_05169.example_3_3_closable_of_admissible` in `ClosabilityExamples.lean`) proves only the $(\Leftarrow)$ direction (admissibility of $\kappa$ implies closability of $\mathcal{E}_{\kappa,\theta}$). The literal $(\Rightarrow)$ converse fails without a local-finiteness hypothesis on $\kappa$: for instance, when $\kappa = \infty \cdot \mathrm{count}$ on $\partial\Omega$, $\mathcal{E}_{\kappa,\theta}$ is closable by Proposition 3.4 even when $\partial\Omega$ contains polar singletons charged by $\kappa$.

## Source & Attribution

- **Title**: *Generalized Nonlocal Robin Laplacian on Arbitrary Domains*
- **Author(s)**: Nouhayla Ait Oussaid, Khalid Akhlil, Sultana Ben Aadi, Mourad El Ouali
- **Copyright**: Copyright © 2021 Nouhayla Ait Oussaid, Khalid Akhlil, Sultana Ben Aadi, Mourad El Ouali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.05169 (`arXiv:2105.05169v1`); DOI: https://doi.org/10.1007/s00013-021-01663-4; Archiv der Mathematik
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, remark, example, lemma, proposition, theorem, and corollary in Sections 2–6 of `main.tex` (`arXiv:2105.05169v1`) is formalized on Sobolev, capacity, measure-theoretic, closed-symmetric-form, and $C_0$-semigroup carriers over arbitrary finite-dimensional real inner product spaces $E$, depending only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where `arXiv:2105.05169v1` states claims with missing local-finiteness or boundary-charging hypotheses or a factor discrepancy (Proposition 3.4, Theorem 3.6 $(\Leftarrow)$, Theorem 3.7, Theorem 5.2 $(\Rightarrow)$, and Example 6.2), this formalization provides both a concrete counterexample disproving the literal statement under all standing assumptions and the sharp amended theorem; see `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2105_05169/Prelims.lean` | §2 relative capacity, polarity, r.q.c. representatives, Beurling–Deny & Ouhabaz criteria; §3 boundary/off-diagonal jump measures, admissibility, and Sobolev traces |
| `Papers/arxiv_2105_05169/Defs.lean` | §3 nonlocal Robin pre-form $(\mathcal{E}_{\kappa,\theta}, E)$ and closed form $(\overline{\mathcal{E}}_{\kappa,\theta}, \mathfrak{D})$; Dirichlet, Neumann, and local Robin forms; §4 self-adjoint operator $\Delta_{\kappa,\theta}$, semigroup, and resolvent |
| `Papers/arxiv_2105_05169/ClosabilityExamples.lean` | Planar singleton polarity, Examples 3.1–3.3, and Proposition 3.4 (counterexample when $\kappa = 0$ + sharp Dirichlet-closure theorem) |
| `Papers/arxiv_2105_05169/Closability.lean` | Polish boundary instances, Lemma 3.5, Remark 3.8(2), and Theorem 3.6 ($(\Rightarrow)$ on $\Gamma_{\kappa,\theta}$, converse counterexample on $\Gamma_{\kappa,\theta}$, and sharp locally-finite $(\iff)$) |
| `Papers/arxiv_2105_05169/Closure.lean` | Theorem 3.7 ($\frac{1}{2}$-prefactor counterexample, form-core density of $E$, and sharp closure identification `closureForm = nonlocalRobinClosedForm`) |
| `Papers/arxiv_2105_05169/SubMarkovian.lean` | §4 Proposition 4.1 (Dirichlet form, positivity, $L^\infty$-contractivity) and Corollary 4.2 (consistent $C_0$-contraction semigroups on $L^p(\Omega)$, $1 \le p < \infty$) |
| `Papers/arxiv_2105_05169/MarkovDomination.lean` | §5 Theorem 5.1, Theorem 5.2 ($(\Leftarrow)$, 1D infinite-$\kappa$ counterexample to $(\Rightarrow)$, and sharp locally-finite $(\iff)$), Theorem 5.3, and Corollary 5.4 |
| `Papers/arxiv_2105_05169/Convergence.lean` | §6 Trotter–Kato form-to-semigroup bridge, Proposition 6.1 (monotone increasing/decreasing vague convergence), and Example 6.2 (zero-measure counterexample + sharp capacity-charging Dirichlet limit) |
| `Papers/arxiv_2105_05169/GammaConvergence.lean` | §6 Definition 6.3 ($\Gamma$-convergence), extended-real energy functional $F_{\kappa,\theta}$, Definition 6.4 ($\gamma$-convergence of measures), and Proposition 6.5 |
| `Papers/arxiv_2105_05169.lean` | Top-level umbrella re-exporting all submodules |

Reusable domain foundations developed alongside this formalization live in `PaperLib/Analysis/DirichletForm/{ClosedSymmetricForm,SymmetricFormConvergence,BeurlingDenyOuhabaz,SubMarkovianLp}.lean` and `PaperLib/Analysis/Sobolev/{RelativeCapacity,QuasiContinuousRep}.lean`.

## TeX-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declarations in `Papers.arxiv_2105_05169` |
|:--- |:--- |
| Definition 2.1 (`main.tex:151–164`) | `IsPolarSet`, `IsRelativelyPolarSet`, `HoldsRelQuasiEverywhere`, `IsQuasiContinuousFun`, `IsRelQuasiContinuousFun` |
| Remark 2.2 & $H^1_0(\Omega)$ trace (`main.tex:166–183`) | `isPolar_iff_isRelPolar_on_domain`, `relCap_le_absCap_on_closure`, `isRelQuasiContinuous_of_quasiContinuous`, `exists_borel_rqc_representative`, `mem_h10_iff_rqc_zero_on_boundary` |
| Theorem 2.3, First Beurling–Deny (`main.tex:208–210`) | `first_beurling_deny_criterion` |
| Theorem 2.4, Second Beurling–Deny (`main.tex:213–216`) | `second_beurling_deny_criterion` |
| Remark 2.5 (`main.tex:220–222`) & Ouhabaz (`main.tex:228–236`) | `subMarkovian_iff_dirichletForm`, `ouhabaz_domination_criterion` |
| §3 Pre-form & admissibility (`main.tex:244–313`) | `Boundary`, `OffDiagBoundary`, `IsSymmetricJumpMeasure`, `hatTheta`, `gammaLocus`, `IsAdmissibleMeasure`, `IsAdmissibleOnGamma`, `IsAdmissiblePair`, `preDomain`, `nonlocalRobinPreForm` |
| Example 3.1 (`main.tex:256–261`) | `example_3_1_preForm_eq`, `example_3_1_seq_not_closable`, `example_3_1_not_closable` |
| Example 3.2 (`main.tex:263–265`) | `example_3_2_not_closable_dirac`, `example_3_2_closable_of_admissible` |
| Example 3.3 (`main.tex:267–269`) | `fractionalJumpMeasure`, `isSymmetricJumpMeasure_fractionalJumpMeasure`, `isAdmissiblePair_fractionalJumpMeasure`, `example_3_3_closable_of_admissible` |
| Proposition 3.4 (`main.tex:282–288`) | `proposition_3_4_hatTheta_counterexample`, `proposition_3_4_hatTheta_counterexample_nonvacuous`, `proposition_3_4_isClosable_of_locallyInfinite_kappa`, `proposition_3_4_closure_eq_dirichlet` |
| Lemma 3.5 (`main.tex:317–319`) | `lemma_3_5_exists_disjoint_compact_pos_theta`, `lemma_3_5_exists_disjoint_compact_pos_theta_symm` |
| Theorem 3.6 (`main.tex:345–347`) | `theorem_3_6_isAdmissibleOnGamma_of_closable`, `theorem_3_6_converse_gamma_counterexample`, `theorem_3_6_converse_gamma_counterexample_nonvacuous`, `theorem_3_6_isClosable_iff_admissible`, `theorem_3_6_isClosable_iff_admissibleOnGamma` |
| Theorem 3.7 (`main.tex:429–440`) | `theorem_3_7_half_factor_counterexample`, `closedDomain`, `nonlocalRobinClosedForm`, `dense_preDomain_in_formHilbert`, `theorem_3_7_closure_eq_nonlocalRobinClosedForm` |
| Remark 3.8(2) (`main.tex:460–468`) | `IsSeparatedCompactAdmissiblePair`, `isSeparatedCompactAdmissiblePair_iff_isAdmissiblePair` |
| §4 Realization of $\Delta_{\kappa,\theta}$ (`main.tex:476–490`) | `nonlocalRobinOperator`, `nonlocalRobinLaplacian`, `nonlocalRobinSemigroup`, `nonlocalRobinResolvent`, `isSelfAdjoint_nonlocalRobinOperator`, `nonlocalRobinSemigroup_generator_eq`, `nonlocalRobinOperator_weak_laplacian` |
| Proposition 4.1 (`main.tex:491–495`) | `proposition_4_1_isDirichletForm`, `proposition_4_1_isSubMarkovian`, `proposition_4_1_isPositiveSemigroup`, `proposition_4_1_semigroup_nonneg`, `proposition_4_1_linfty_contraction` |
| Corollary 4.2 (`main.tex:523–525`) | `nonlocalRobinLpSemigroup`, `corollary_4_2_consistent_ae`, `corollary_4_2_two_eq`, `corollary_4_2_generator_two_eq` |
| Theorem 5.1 (`main.tex:534–536`) | `theorem_5_1_dirichlet_le_nonlocalRobin` |
| Theorem 5.2 (`main.tex:562–565`) | `theorem_5_2_domination_neumann_of_theta_zero`, `theorem_5_2_infinite_kappa_counterexample`, `theorem_5_2_infinite_kappa_counterexample_nonvacuous`, `theorem_5_2_domination_neumann_iff` |
| Theorem 5.3 (`main.tex:591–596`) | `isAdmissibleMeasure_add_two_hatTheta`, `theorem_5_3_local_le_nonlocalRobin` |
| Corollary 5.4 (`main.tex:624–631`) | `localRobin_semigroup_antitone`, `corollary_5_4_local_le_nonlocalRobin_of_ge` |
| Proposition 6.1 (`main.tex:645–648`) | `TendstoVague`, `proposition_6_1_monotone_increasing_resolvent`, `proposition_6_1_monotone_increasing_semigroup`, `proposition_6_1_monotone_decreasing_resolvent`, `proposition_6_1_monotone_decreasing_semigroup` |
| Example 6.2 (`main.tex:681–685`) | `example_6_2_zero_counterexample`, `EnforcesDirichletBoundary`, `IsCapacityChargingMeasure`, `enforcesDirichletBoundary_of_isCapacityChargingMeasure`, `example_6_2_tendsto_dirichlet_resolvent`, `example_6_2_tendsto_dirichlet_semigroup`, `example_6_2_nonvacuous_witness` |
| Definition 6.3 (`main.tex:690–702`) | `IsGammaConvergent`, `isGammaConvergent_iff_tendstoGamma` |
| Energy functional & Definition 6.4 (`main.tex:715–728`) | `energyFunctional`, `TendstoGammaMeasures`, `tendstoGammaMeasures_iff_tendstoGamma` |
| Proposition 6.5 (`main.tex:731–733`) | `proposition_6_5_gamma_resolvent_convergence`, `proposition_6_5_gamma_semigroup_convergence` |

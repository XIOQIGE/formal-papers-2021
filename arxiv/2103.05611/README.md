# Optimal Pricing with a Single Point (`arXiv:2103.05611v2`)

## Formalization Notes

All citations below refer to the compiled LaTeX source `Main_MS_paper_R1.tex` (`arXiv:2103.05611v2`,
Amine Allouah, Achraf Bahamou, and Omar Besbes, *Optimal Pricing with a Single Point*). Every
discrepancy below is accompanied by a formal counterexample proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) in
[`Errata.lean`](Papers/arxiv_2103_05611/Errata.lean) or
[`Asymptotics.lean`](Papers/arxiv_2103_05611/Asymptotics.lean), alongside the amended statement
proved in the main modules.

### 1. $\alpha$-Virtual Value Definition (§2)

- **Source text**: Section 2 defines $\alpha$-strongly regular distributions via
  "$(1 - \alpha) v - \overline{F}(v)/f(v)$ is non-increasing", whereas the preceding paragraph
  ("non-decreasing virtual value $v - \overline{F}(v)/f(v)$") and Appendix A define
  $\phi_F^\alpha(v) := (1 - \alpha) v - \overline{F}(v)/f(v)$ as non-decreasing.
- **Counterexample and formalization**: `Papers.arxiv_2103_05611.expMeasure_virtualValue_not_antitone`
  verifies that `expMeasure 1` belongs to `alphaRegularDistSet 0 1 {Real.exp (-1)}` while
  $v \mapsto (1 - 0)v - \overline{F}(v)/f(v) = v - 1$ is strictly increasing on $(0, \infty)$.
- **Formalization**: `Papers.arxiv_2103_05611.IsAlphaStronglyRegular`
  ([`Model.lean`](Papers/arxiv_2103_05611/Model.lean)) uses the monotone non-decreasing
  $\alpha$-virtual value $(1 - \alpha)v - \overline{F}(v)/f(v)$ on the open support interval.

### 2. Interval-Uncertainty Nature Reduction (Proposition F.1)

- **Source text**: In `Main_MS_paper_R1.tex` (v2), Eq. (3.4) for Theorem 3.1 already uses the
  split domain $[\underline{r}_\alpha(w, q), w) \cup [w, \overline{r}_\alpha(w, q)]$ (with the
  convention $[w, \overline{r}_\alpha(w, q)] := \emptyset$ whenever $\overline{r}_\alpha(w, q) < w$).
  In Appendix F, however, Proposition F.1 still writes the closed left branch
  $[\underline{r}_\alpha(w, q_l), w]$, lower integral limit $\underline{r}_\alpha(w, q_l)$
  instead of $0$, and $(w, q)$ instead of $(1, q_h)$.
- **Counterexample and formalization**: `Papers.arxiv_2103_05611.eq_subset_literal_omits_mem` and
  `Papers.arxiv_2103_05611.eq_subset_literal_refutes_thm_LB_1D` document why the split-domain
  convention is necessary whenever $\overline{r}_\alpha(w, q) < w$ (at $\alpha = 1, w = 1,
  q = e^{-2}$, $\overline{r}_1(1, q) = 1/2 < 3/4$ while $F_{1, 3/4, 1, q} \in \mathcal{F}_1(1, \{q\})$
  has optimal reserve $3/4$, and $\Psi = \delta_{1/2}$ achieves worst-case ratio $\ge 3/4$ on
  $[1/3, 1/2]$ but $\le 2/3$ on $\mathcal{F}_1(1, \{q\})$).
- **Formalization**: `reducedParamSet`
  ([`NatureReduction.lean`](Papers/arxiv_2103_05611/NatureReduction.lean)) uses
  $\{r \ge \underline{r}_\alpha(w, q) \mid r < w \lor (r: \mathrm{WithTop}\ \mathbb{R}) \le
  \overline{r}_\alpha(w, q)\}$, and `reducedDistSetInterval` /
  `maximinRatio_alphaRegularDistSet_Icc_eq_reduced`
  ([`MechanismReduction.lean`](Papers/arxiv_2103_05611/MechanismReduction.lean)) formalize the
  repaired Proposition F.1 with lower integral limit $0$, $(1, q_h)$, and left branch
  $[\underline{r}_\alpha(w, q_l), w)$.

### 3. Feasibility Set $\mathcal{B}_l$ at $r^* = w$ (Lemma C.4)

- **Source text**: Lemma C.4 characterizes $\mathcal{B}_l$ on $[0, w] \times [0, 1]$ and includes
  $r^* = w$ with $q^* = 1$ even when $q < 1$ (since $q / \Gamma_\alpha(w/w - 1) = q$).
- **Counterexample and formalization**:
  `Papers.arxiv_2103_05611.lem_opt_feas_literal_counterexample` verifies that $(1, 1)$ satisfies
  every literal inequality of $\mathcal{B}_l$ at $\alpha = 1, w = 1, q = 1/2$, while
  $(1, 1) \notin \mathcal{B}_1(1, 1/2)$ because $\overline{F}(1) = 1/2 \ne 1$.
- **Formalization**: `mem_feasibleReservePairSet_iff`
  ([`NatureReduction.lean`](Papers/arxiv_2103_05611/NatureReduction.lean)) separates $r^* < w$
  ($\mathcal{B}_l$), $r^* = w$ ($q^* = q$ and $w \le \overline{r}_\alpha(w, q)$), and $r^* > w$
  ($\mathcal{B}_h$). Reserve-price uniqueness in the proof of Lemma C.3 is also bypassed via direct
  revenue comparison.

### 4. Deterministic Inner Infimum Reduction (Proposition D.1)

- **Source text**: Proposition D.1 prints the formula for $\mu_{1,q}(p) \le 1$ under the symbol
  $\mu_q(p)$ instead of the reciprocal $1 / \mu_{1,q}(p) \ge 1$ used in its proof. (Additionally,
  $\alpha^{\alpha/(\alpha-1)}$ at $\alpha = 1$ and the left-hand term at $p = 1$ are interpreted by
  their continuous $\alpha \to 1^-$ limit $e$ and $p \to 1^-$ limit $q$, formalized in
  `detPbRightConst` and `detRatioPb`.)
- **Counterexample and formalization**:
  `Papers.arxiv_2103_05611.thm_deterministic_perf_pb_literal_muQ_false` proves that at $q = 1/4$,
  substituting `muOneQ` into $(q/e)\mu e^\mu$ yields $\le 1/4$ across $[1/(1+\log q^{-1}), 1]$,
  strictly below the true MHR deterministic maximin ratio.
- **Formalization**: `muQ` and `detRatioPb_one_eq`
  ([`Deterministic.lean`](Papers/arxiv_2103_05611/Deterministic.lean)), together with
  `detPbRightConst` and `detRatioPb`
  ([`DeterministicRegular.lean`](Papers/arxiv_2103_05611/DeterministicRegular.lean)), formalize the
  amended formula.

### 5. Deterministic Regular Ratio Properties (Lemma D.1)

- **Source text**: Items 1 and 2 of Lemma D.1 write $[1, q]$ instead of $[q, 1]$; item 2 claims
  $\forall p \in [q, 1], R_3(p, q) \le R_2(p, q) \iff q \ge 1/2$; and item 5 states that for
  $p \le 1 - (1 - 2q)^2 / (1 - q)$, $R_1(p, q) \le R_2(p, q) \iff q \ge 1/4$.
- **Counterexample and formalization**:
  `Papers.arxiv_2103_05611.ratio_regular_properties_literal_item2_false` shows
  $\forall p \in [2/5, 1], R_3(p, 2/5) \le R_2(p, 2/5)$ even though $2/5 < 1/2$, and
  `Papers.arxiv_2103_05611.ratio_regular_properties_literal_item5_false` shows at
  $q = 9/25 \ge 1/4$ and $p = 1/2 \le 1 - (1 - 2q)^2/(1 - q)$ that $R_2(p, q) < R_1(p, q)$.
- **Formalization**: `ratio_regular_properties`
  ([`DeterministicRegular.lean`](Papers/arxiv_2103_05611/DeterministicRegular.lean)) establishes
  the sharp threshold $q \ge (3 - \sqrt{5})/2$ for item 2 and the exact characterization
  $R_1(p, q) \le R_2(p, q) \iff p \ge 2\sqrt{q}/(1 + \sqrt{q})$ (and at the cutoff $p_{\mathrm{cut}}$,
  iff $q \ge 1/4$) for item 5.

### 6. Truncation Bound (Lemma E.1)

- **Source text**: Lemma E.1 states the truncation penalty as
  $1 / (q (1 + (q^{-1} - 1) b)^2) \mathbf{1}\{b \le \overline{r}_\alpha\}$, whereas the proof
  derives linear $(1 + (q^{-1} - 1) b)$ and assumes $w = 1$ rather than $b / w$.
- **Counterexample and formalization**: `Papers.arxiv_2103_05611.lem_bsupport_literal_false`
  ($\alpha = 0, w = 1, q = 1/2, b = 2, r = 10, \Psi = \delta_{10}$ gives $11/15 < 7/9$) and
  `Papers.arxiv_2103_05611.lem_bsupport_unscaled_false` ($w = 10, b = 20, q = 1/2, r = 100$
  refutes the unscaled $b$ denominator even without the square).
- **Formalization**: `competitiveRatio_truncateMech_ge`
  ([`MechanismReduction.lean`](Papers/arxiv_2103_05611/MechanismReduction.lean)) uses the sharp
  $b / w$-scaled penalty $1 / (q (1 + (q^{-1} - 1)(b / w))) \mathbf{1}\{b < \overline{r}_\alpha(w, q)\}$.

### 7. Grid Reduction (Proposition 5.1 and Proposition F.2)

- **Source text**: Proposition 5.1 requires only $0 < a_1 \le w \le a_N$ (omitting
  $a_1 \le \underline{r}_\alpha(w, q)$), and both Proposition 5.1 and Proposition F.2 omit $a_N / w$
  price-scale normalization in the truncation penalty.
- **Counterexample and formalization**:
  `Papers.arxiv_2103_05611.thm_mechanismreduction_literal_a0_false` (grid on $[9/10, 20]$ with
  $w = 1, q = 1/10$, where $\underline{r}_0 = 1/10 < 9/10$),
  `Papers.arxiv_2103_05611.thm_mechanismreduction_literal_unscaled_false`, and
  `Papers.arxiv_2103_05611.thm_mechanismreduction_uncertainty_unscaled_false` ($w = 1000$ grid on
  $[750, 1000]$) refute the literal bounds on canonical grids.
- **Formalization**: `exists_discreteMech_worstCaseRatio_ge` and
  `exists_discreteMech_worstCaseRatio_Icc_ge`
  ([`MechanismReduction.lean`](Papers/arxiv_2103_05611/MechanismReduction.lean)) require
  $0 < a_0 \le \underline{r}_\alpha(w, q_l)$, $w \le a_N$, and include $a_N / w$ scaling.

### 8. Lower-Bound Linear Programs (Theorem 5.1 and Theorem 6.1)

- **Source text**: The lower-bound linear programs in Sections 5.1 and 6 (Theorem 5.1 and
  Theorem 6.1) omit $a_0 \le \underline{r}_\alpha(w, q_l)$ (and
  $a_{2N+1} \le \overline{r}_\alpha(w, q_h)$ when $w < \overline{r}_\alpha(w, q_h)$) from their
  grid hypotheses, use non-uniform grid indexing across parts (i) and (ii), and omit the right-tail
  truncation penalty (or tail constraint) in part (i).
- **Counterexample and formalization**:
  `Papers.arxiv_2103_05611.eq_small_LP_literal_exceeds_maximinRatio` (with
  `Papers.arxiv_2103_05611.maximinRatio_regular_threeQuarters_le`) exhibits feasible weights on the
  5-point grid $[3/4, 17/20, 19/20, 1, 1001/1000]$ achieving objective $9/11 > 503/800 \ge
  \mathcal{R}$, and `Papers.arxiv_2103_05611.lpLowerVal_exceeds_maximinRatio` confirms the same
  overflow even on the 6-point grid when the truncation penalty or tail constraint is omitted.
- **Formalization**: [`RandomizedLP.lean`](Papers/arxiv_2103_05611/RandomizedLP.lean) formalizes
  both the truncation-penalized soundness theorem (`lpLowerVal_sub_trunc_le_maximinRatio_Icc` /
  `_singleton`) and the zero-penalty attainment and lower-bound theorems with restored tail
  constraint (`exists_discreteMech_lpLowerValTail_le_worstCaseRatio_Icc` / `_singleton`,
  `lpLowerValTail_le_maximinRatio_Icc` / `_singleton`) on a unified $(2N+2)$-point grid, while
  [`RandomizedLPConvergence.lean`](Papers/arxiv_2103_05611/RandomizedLPConvergence.lean) proves
  matching $O(1/\sqrt{N})$ convergence for both `lpLowerValTail`
  (`exists_grid_maximinRatio_Icc_le_lpLowerValTail_add_div_sqrt` / `_singleton`) and the
  truncation-penalized `lpLowerVal` objective
  (`exists_grid_maximinRatio_Icc_le_lpLowerVal_sub_trunc_add_div_sqrt` / `_singleton`)
  (Theorem 5.1 (ii) and Theorem 6.1 (ii)).

### 9. Asymptotic Bounds at $q \to 0$ and $q \to 1$ (Proposition 5.2 and Proposition 5.3)

- **Source text**:
  1. Section 5.2 asserts uniform $\Theta(1 / \log(q^{-1}))$ scaling for both regular and MHR
     distributions, whereas Step 2 of the proof of Proposition 5.2 in Appendix E analyzes only
     $\alpha = 0$ distributions.
  2. In Step 1 of the proof of Proposition 5.3 in Appendix E, substituting $q \ge 3/4$ replaces
     $q^2$ by $9/4$ instead of $9/16$ and reverses monotonicity in
     $2(q - 1/2) \log((1 - q)^{-1}) + q$, giving $(9/6)/\log((1 - q)^{-1})$. In Step 2, the
     adversarial mixture uses $\alpha = 0$ laws $F_0 \in \mathcal{F}_0$, which lower-bound
     $\mathcal{F}_\alpha$ for $\alpha > 0$.
- **Counterexample and formalization**:
  `Papers.arxiv_2103_05611.not_exists_mhr_small_q_upper_inv_log`
  ([`Asymptotics.lean`](Papers/arxiv_2103_05611/Asymptotics.lean)) proves that no uniform $c_2 > 0$
  satisfies $\mathcal{R}(\mathcal{P}, \mathcal{F}_1(w, \{q\})) \le c_2 / \log(q^{-1})$ for all
  $q \in (0, 2/5)$, since `maximinRatio_mhr_lower_small_q` gives a lower bound of
  $(1/2)/\log(1 + \log(q^{-1}))$.
  `Papers.arxiv_2103_05611.lem_qonebounds_proof_constant_false`
  ([`Errata.lean`](Papers/arxiv_2103_05611/Errata.lean)) proves that
  $(9/6)/\log(1/(1 - 3/4)) > 1 \ge \mathcal{R}$ at $q = 3/4$.
- **Formalization**: [`Asymptotics.lean`](Papers/arxiv_2103_05611/Asymptotics.lean) proves literal
  Proposition 5.2 (`maximinRatio_small_q_bounds`), uniform $\Theta(1/\log(q^{-1}))$ bounds for
  $\alpha = 0$ (`regular_small_q_bounds_uniform`), and uniform $\Theta(1/\log((1 - q)^{-1}))$
  bounds for all $\alpha \in [0, 1]$ (`maximinRatio_large_q_bounds_uniform`,
  `maximinRatio_large_q_bounds`) using the valid lower constant $(1/4)\log 2$ and an explicit
  $\alpha = 1$ upper-bound mixture.

### 10. Upper-Bound Linear Program (Appendix F)

- **Source text**: In the Appendix F upper-bound linear program, the lower integral limit is
  written as $\underline{r}_\alpha(w, q_l)$ instead of $0$, the upper index stops at $2N-1$ instead
  of $2N$, a misplaced closing bracket before $p_{2N+1}$ multiplies the entire tail RHS by
  $p_{2N+1}$, and $p_{2N+1}$ is omitted from $\sum p_j \le 1$ and $p_i \ge 0$.
- **Counterexample and formalization**: `Papers.arxiv_2103_05611.apx_upb_params_literal_tail_zero`
  shows that when $p_{2N+1} = 0$, the literal bracket placement makes the tail constraint RHS
  identically $0$.
- **Formalization**: [`UpperBoundLP.lean`](Papers/arxiv_2103_05611/UpperBoundLP.lean) formalizes
  the corrected upper-bound LP (`lpUpperVal`, `lpUpperLeftVal`) and proves
  `maximinRatio_alphaRegularDistSet_Icc_le_lpUpperVal` and
  `maximinRatio_alphaRegularDistSet_Icc_le_lpUpperLeftVal`.

## Source & Attribution

- **Title**: *Optimal Pricing with a Single Point*
- **Author(s)**: Amine Allouah, Achraf Bahamou, Omar Besbes
- **Copyright**: Copyright © 2021 Amine Allouah, Achraf Bahamou, Omar Besbes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.05611 (`arXiv:2103.05611v2`); arXiv cs.GT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, constructions, lemmas,
propositions, and theorems (all 24 labeled statements plus the Appendix F upper-bound linear
program) in `Main_MS_paper_R1.tex` (`arXiv:2103.05611v2`). Every result is proved inside
`namespace Papers.arxiv_2103_05611` strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Where literal formulas or hypotheses in `arXiv:2103.05611v2` contain minor local discrepancies
(such as omitted boundary/scaling conditions, reversed inequalities, or a misplaced bracket in the
Appendix F LP), the main modules prove the repaired mathematical statements and
`Papers/arxiv_2103_05611/Errata.lean` gives self-contained counterexamples on the canonical
pricing carriers refuting the literal source typos (see [Formalization Notes](#formalization-notes)).
In particular, while the pointwise asymptotic small-$q$ bound (Proposition 5.2) holds as literally
quantified ($\forall q \in (0, 0.4), \forall \alpha \in [0, 1], \exists c_1, c_2 > 0, \dots$),
`Papers.arxiv_2103_05611.not_exists_mhr_small_q_upper_inv_log` establishes that no uniform
$O(1 / \log(q^{-1}))$ upper bound holds for MHR distributions ($\alpha = 1$).

Numerical data plots (Figures 1–7), table summaries (Table 1), empirical binomial
confidence-interval heuristics in the Sensitivity Analysis of Section 6, and fixed LP
implementation numbers ($N = 2500$, $\eta = 10^{-5}$, $b = 250$ in Appendix F) are
empirical/numerical illustrations rather than formal theorem statements; the analytical LP lower
and upper bounds are formalized for arbitrary grids and parameters.

## Canonical Upstream Carriers Used

- `PaperLib.Probability.Cdf.Basic` (`ProbabilityTheory.IsCdf`)
- `PaperLib.Statistics.Survival.Defs` (`ProbabilityTheory.survivalFun`)
- `TauCeti.Probability.Distributions.Exponential.Basic` (`expMeasure`, used for canonical MHR/regular distribution witnesses)
- `PaperLib.Analysis.SpecialFunctions.LambertW` (`Real.lambertW`, used in closed-form MHR deterministic pricing and $\hat{q}$ characterization)

## Module & Theorem Map

All modules reside in `Papers/arxiv_2103_05611/` and are re-exported by
[`Papers/arxiv_2103_05611.lean`](Papers/arxiv_2103_05611/).

| Module | Paper Section / Appendix | Key Formalized Items |
|:--- |:--- |:--- |
| [`ParetoKernel.lean`](Papers/arxiv_2103_05611/ParetoKernel.lean) | §3 (Eq. (3.1)) | Generalized Pareto kernel `gammaAlpha` ($\Gamma_\alpha$), inverse `gammaAlphaInv` ($\Gamma_\alpha^{-1}$), interpolant `condSurvivalH` ($\overline{H}_\alpha$), derivatives, monotonicity |
| [`Model.lean`](Papers/arxiv_2103_05611/Model.lean) | §2 (Problem formulation) | `survival`, `mechSet` ($\mathcal{P}$), `detMechSet` ($\mathcal{P}_d$), `expectedRevenue`, `oracleOpt` ($\mathrm{opt}(F)$), `competitiveRatio`, `worstCaseRatio`, `maximinRatio`, `generalDistSet` ($\mathcal{G}(w, I)$), `IsAlphaStronglyRegular`, `alphaRegularDistSet` ($\mathcal{F}_\alpha(w, I)$), Yao minimax upper bounds |
| [`SingleCrossing.lean`](Papers/arxiv_2103_05611/SingleCrossing.lean) | §3, App. A (Lemma 3.1, Lemma A.1) | `condSurvivalH_alphaVirtualValue` (Lemma A.1), `singleCrossing_alphaRegular_le`, `singleCrossing_alphaRegular_ge` (Lemma 3.1) |
| [`RegularRevenue.lean`](Papers/arxiv_2103_05611/RegularRevenue.lean) | App. A (Lemma A.2) | `reserve_price_gamma_lambda`, `mul_condSurvivalH_le_max`, unimodality of $v \mapsto v\overline{F}(v)$, quantity-space revenue secant concavity |
| [`TwoPiecePareto.lean`](Papers/arxiv_2103_05611/TwoPiecePareto.lean) | App. C (Lemma C.1) | Two-piece Pareto laws `twoPieceCdf` / `twoPieceMeasure` ($G_{w_1,q_1,w_2,q_2}$), `twoPieceMeasure_mem_alphaRegularDistSet_iff` (Lemma C.1) |
| [`EdgeCases.lean`](Papers/arxiv_2103_05611/EdgeCases.lean) | §2, App. B (Proposition 2.1, Lemma B.1) | `worstCaseRatio_alphaRegular_zero_or_one` ($q \in \{0, 1\}$, Lemma B.1), `worstCaseRatio_generalDistSet_eq_zero` ($\mathcal{G}(w, I)$, Proposition 2.1) |
| [`NatureReduction.lean`](Papers/arxiv_2103_05611/NatureReduction.lean) | §3, App. C (Theorem 3.1, Lemmas C.2–C.5) | `rLower`, `rUpper`, `worstCaseDistF`, `reducedDistSet`, `worstCaseDistF_mem_alphaRegularDistSet` (Lemma C.2), `mem_feasibleReservePairSet_iff_twoPiece` (Lemma C.3), `mem_feasibleReservePairSet_iff` (Lemma C.4), `competitiveRatio_twoPieceMeasure_antitoneOn_q` (Lemma C.5), `maximinRatio_alphaRegularDistSet_eq_reduced` (Theorem 3.1) |
| [`DeterministicRegular.lean`](Papers/arxiv_2103_05611/DeterministicRegular.lean) | §4, App. D (Proposition D.1, Lemma D.1, Theorem 4.1 for $\alpha = 0$) | `muAlpha`, `detRatioPb`, `maximinRatio_detMechSet_eq_sSup_detRatioPb` (Proposition D.1), `ratio_regular_properties` (Lemma D.1), `maximinRatio_detMechSet_regular`, `worstCaseRatio_optDetPriceRegular` (Theorem 4.1) |
| [`Deterministic.lean`](Papers/arxiv_2103_05611/Deterministic.lean) | §4, App. D (Proposition D.1, Lemma D.2, Theorem 4.1 for $\alpha = 1$) | `muOneQ`, `muQ`, `betaQ`, `rhoQ`, `qHat` ($\hat{q} \in (0.52, 0.53)$, Lemma D.2), `detRatioPb_one_eq`, `maximinRatio_detMechSet_mhr`, `worstCaseRatio_optDetPriceMhr` (Theorem 4.1) |
| [`MechanismReduction.lean`](Papers/arxiv_2103_05611/MechanismReduction.lean) | §5.1, §6, App. E–F (Lemmas E.1–E.2, Proposition 5.1, Propositions F.1–F.2) | `discreteMech`, `truncateMech`, `shiftMassMech`, `competitiveRatio_truncateMech_ge` (Lemma E.1), `competitiveRatio_shiftMassMech_ge` (Lemma E.2), `exists_discreteMech_worstCaseRatio_ge` (Proposition 5.1), `maximinRatio_alphaRegularDistSet_Icc_eq_reduced` (Proposition F.1), `exists_discreteMech_worstCaseRatio_Icc_ge` (Proposition F.2) |
| [`UpperBoundLP.lean`](Papers/arxiv_2103_05611/UpperBoundLP.lean) | App. F (Upper-bound LP) | `rUpperRevBound`, `lpUpperVal`, `lpUpperLeftVal`, `maximinRatio_alphaRegularDistSet_Icc_le_lpUpperVal`, `maximinRatio_alphaRegularDistSet_Icc_le_lpUpperLeftVal` |
| [`RandomizedLP.lean`](Papers/arxiv_2103_05611/RandomizedLP.lean) | §5.1, §6, App. E–F (Theorem 5.1 (i), Theorem 6.1 (i)) | `lpLowerVal`, `lpLowerValTail`, `lpLowerVal_sub_trunc_le_maximinRatio_singleton` & `_Icc`, `exists_discreteMech_lpLowerValTail_le_worstCaseRatio_singleton` & `_Icc`, `lpLowerValTail_le_maximinRatio_singleton` & `_Icc` |
| [`RandomizedLPConvergence.lean`](Papers/arxiv_2103_05611/RandomizedLPConvergence.lean) | §5.1, §6, App. E–F (Theorem 5.1 (ii), Theorem 6.1 (ii)) | `exists_grid_maximinRatio_singleton_le_lpLowerValTail_add_div_sqrt` & `_Icc_le_lpLowerValTail_add_div_sqrt`, `exists_grid_maximinRatio_singleton_le_lpLowerVal_sub_trunc_add_div_sqrt` & `_Icc_le_lpLowerVal_sub_trunc_add_div_sqrt` |
| [`Asymptotics.lean`](Papers/arxiv_2103_05611/Asymptotics.lean) | §5.2, App. E (Propositions 5.2–5.3) | `maximinRatio_small_q_bounds`, `regular_small_q_bounds_uniform`, `maximinRatio_mhr_lower_small_q`, `not_exists_mhr_small_q_upper_inv_log` (Proposition 5.2); `maximinRatio_regular_lower_large_q`, `maximinRatio_mhr_upper_large_q`, `maximinRatio_large_q_bounds_uniform`, `maximinRatio_large_q_bounds` (Proposition 5.3) |
| [`Errata.lean`](Papers/arxiv_2103_05611/Errata.lean) | §2–§6, App. C–F | Standard-Lean-axiom counterexamples refuting the literal source discrepancies documented in [Formalization Notes](#formalization-notes) |

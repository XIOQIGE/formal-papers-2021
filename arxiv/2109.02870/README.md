# `arXiv:2109.02870`: Convergence of a Spectral Regularization of a Time-Reversed Reaction-Diffusion Problem

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) of:

> Vo Anh Khoa, *Convergence of a spectral regularization of a time-reversed reaction-diffusion
> problem with high-order Sobolev-Gevrey smoothness*, `arXiv:2109.02870` (`prob4.tex`).

## Formalization Notes

During formalization of *Convergence of a spectral regularization of a time-reversed
reaction-diffusion problem with high-order Sobolev-Gevrey smoothness* (`arXiv:2109.02870`,
`prob4.tex`), the following statement discrepancies, domain restrictions, display typos, and
hypothesis clarifications were observed. For each discrepancy, we record: (1) exact source location
(using the compiled numbering of `prob4.tex`), (2) mathematical explanation and counterexample,
(3) compiling Lean 4 counterexample, and (4) sharp repaired Lean 4 theorem(s).

---

### Note 1: Opposite Sign on Nonlinear Source Term in Weak Formulation (Theorem 2)

1. **Source location**: `prob4.tex`, Section 1.2, Theorem 2 (lines 162–176; display at line 171).
2. **Mathematical issue and counterexample**: Line 78 defines the PDE $u_t + \mathcal{A}u = F(u)$, whose weak formulation is $\langle u_t, v\rangle + \langle \mathcal{A}^{1/2}u, \mathcal{A}^{1/2}v\rangle = \langle F(u), v\rangle$. However, line 171 writes $+\langle F(u), v\rangle = 0$ on the left-hand side (which corresponds to $u_t + \mathcal{A}u = -F(u)$). Taking $\Omega = (0, 2\pi)$ ($d = 1, p = 1$), constant source $F \equiv 1$, $g_0 = 0$, and $T > 0$, the unique mild forward solution is $u(t) = (1 - e^{-t})\mathbf{1}$; testing the literal-sign equation against $v = \mathbf{1}$ gives $4\pi = 0$ for a.e. $t \in (0, T)$.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2109_02870.IsForwardHeatWeakLiteralSign` and `Papers.arxiv_2109_02870.thm_forward_erratum_disproof` in [`Papers/arxiv_2109_02870/ForwardProblem.lean`](Papers/arxiv_2109_02870/ForwardProblem.lean).
4. **Sharp amended theorem**:
   - `Papers.arxiv_2109_02870.IsForwardHeatWeak` and `Papers.arxiv_2109_02870.thm_forward_repaired` in [`Papers/arxiv_2109_02870/ForwardProblem.lean`](Papers/arxiv_2109_02870/ForwardProblem.lean) prove under standard Lean axioms existence, uniqueness, weak-solution identity (with the true $= \langle F(u), v\rangle$ sign), $H_\#^p$ continuity, $L^2(0, T^*; H_\#^2)$ regularity, $H^1_t$ regularity, and half-Gevrey $G_t^{p/2}$ regularity for all $t \in [0, T^*)$ for entire real-analytic $F$.

---

### Note 2: Symmetric-Interval Singularity / Lipschitz Violations in Reaction Laws (Remark 1, Eq. (1.7))

1. **Source location**: `prob4.tex`, Section 1.1–1.2, Remark 1 (lines 117–136) and Eq. (1.7) (lines 225–237).
2. **Mathematical issue and counterexample**: Line 226 evaluates $\sup_{|w| \le M} |\partial_w F(w)| \le L(M)$ on symmetric intervals $[-M, M]$ for the biological/chemical laws of Remark 1:
   - **Gompertz** ($F(w) = a w - b w \log w$, $L(M) = |a| + |b| M$): fails on $[-M, M]$ for non-positive/small $w$; with $a = 0, b = 1, M = 1$, $w = e^{-3} \in [-1, 1]$ gives $|F'(e^{-3})| = |\log(e^{-3}) + 1| = 2 > 1 = |0| + |1|\cdot 1$ (and $\log w$ is singular at $w \le 0$).
   - **de Pillis–Radunskaya** ($F(w) = a w^N / (b + w^N)$, $L(M) = |a/b| N M^{N-1}$): fails for negative $w$; with $a = 1, b = 1, N = 1, M = 1$, the denominator $1 + w^1$ vanishes at $w = -1 \in [-1, 1]$, and at $w = -1/2 \in [-1, 1]$ we get $F'(-1/2) = 4 > 1 = |a/b| N M^{N-1}$.
   - **Arrhenius ($a < 0$)** ($F(w) = e^{a w}$, $L(M) = |a|$): fails on $[-M, M]$ for $w < 0$; with $a = -1, M = 1$, at $w = -1 \in [-1, 1]$ we get $|F'(-1)| = e^1 > 1 = |{-1}|$.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2109_02870.gompertz_symmetric_interval_disproof`, `Papers.arxiv_2109_02870.dePillisRadunskaya_neg_domain_disproof`, and `Papers.arxiv_2109_02870.arrhenius_neg_a_symmetric_interval_disproof` in [`Papers/arxiv_2109_02870/SectionOneTwoErrata.lean`](Papers/arxiv_2109_02870/SectionOneTwoErrata.lean).
4. **Sharp amended theorem**:
   - `Papers.arxiv_2109_02870.rem_one_models` in [`Papers/arxiv_2109_02870/ReactionModels.lean`](Papers/arxiv_2109_02870/ReactionModels.lean) establishes all four derivative and Lipschitz bounds on their exact valid non-singular domains: $[-M, M]$ for von Bertalanffy and Arrhenius ($a \ge 0$); $[\exp(-(M - 1)), \exp(M - 1)]$ ($M \ge 1$) for Gompertz; $[0, M]$ ($b > 0, N \ge 1$) for de Pillis–Radunskaya; and $[0, M]$ for Arrhenius ($a < 0$).

---

### Note 3: Case 1 `(C₂)` Spectral Commutation Failure and `L²` vs `L` Grönwall Exponent (Theorem 3)

1. **Source location**: `prob4.tex`, Section 2.2.1, Theorem 3 (lines 496–574; specifically lines 501, 506, 548, 553, 556, 561, 569).
2. **Mathematical issue and counterexample**:
   - **Nonlinear spectral commutation step (`prob4.tex:548`)**: The proof pulls the cut-off projection $E_{\lambda_\varepsilon}$ through the nonlinearity $F$ so as to dominate $\|P_\varepsilon(F(u) - F(\bar{u}))\|_{H^p}$ by $L \|P_\varepsilon(u - \bar{u})\|_{H^p}$. Even for $F(w) = w^2$ ($F(0) = 0$) and $u(x) = 2\cos x$ on $(0, 2\pi)$ with cutoff $C = 1$ (killing modes $k = \pm 1$), $P_1 u = 0$ hence $P_0(F(P_1 u) - F(0)) = 0$, whereas $F(u)(x) = 2 + 2\cos(2x)$ has nonzero $0$-th Fourier mode $2$.
   - **`L²` vs `L` Grönwall exponent (`prob4.tex:501, 506, 553, 556, 561, 569`)**: Starting from the energy-like integral inequality on line 548, Grönwall's lemma adds $+ 2 L^2 (T - t)$ inside the $H^p$-norm-squared exponent, yielding $e^{(T-t)L^2}$ in the norm rather than $e^{(T-t)L}$ when $L < 1$. On $(0, 2\pi)$ ($d = 1, s = 1, T = 2, C_{\mathrm{cut}} = 1$) with globally $(1/2)$-Lipschitz $F(w) = -(1/2)w$ ($L_F = 1/2$, $L_F^2 = 1/4$) and $g_T^\varepsilon = \mathbf{1}$, $u_\varepsilon(t) = e^{(2-t)(3/2)}\mathbf{1}$ satisfies `IsBackwardHeatCutMild`, yet $\|u_\varepsilon(0)\|_{H^1} = e^3 \sqrt{2\pi} > e^{5/2}\sqrt{2\pi} = e^{2(1 + (1/2)^2)}\|g_T^\varepsilon\|_{L^2}$.
   - **Balancing `C_ε^{p/2}` and missing `δ`-dependence (`prob4.tex:556, 561`)**: Line 556 prints $C_\varepsilon^p$ for $\sigma_t$ before line 561 prints $C_\varepsilon^{p/2}$, and $\log(a) > 1 - a^{-1}$ only eliminates $C_\varepsilon^{-p}$ up to multiplicative constants.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2109_02870.thm3_C2_commutation_disproof` and `Papers.arxiv_2109_02870.thm3_gronwall_L_sq_disproof` in [`Papers/arxiv_2109_02870/SectionOneTwoErrata.lean`](Papers/arxiv_2109_02870/SectionOneTwoErrata.lean).
4. **Sharp amended theorems**:
   - `Papers.arxiv_2109_02870.thm3_linear_vsc` in [`Papers/arxiv_2109_02870/SpectralCutoff.lean`](Papers/arxiv_2109_02870/SpectralCutoff.lean) proves the exact variational source condition `InnerProductSpace.IsVariationalSourceCond` in the linear case ($F = 0$).
   - `Papers.arxiv_2109_02870.thm3_repaired_rate` and `Papers.arxiv_2109_02870.cor1_repaired` in [`Papers/arxiv_2109_02870/SpectralCutoff.lean`](Papers/arxiv_2109_02870/SpectralCutoff.lean) prove the uniform $O(\varepsilon^{t/(T + t + s/2)})$ Hölder convergence rate and conditional stability for general globally $L_F$-Lipschitz nonlinearities $F$ under standard Lean axioms via `PeriodicBox.norm_sub_backwardHeatCut_le` (using the true Grönwall factor $e^{L_F (T - t)}$ and true cutoff `cutoffParamCase1`).

---

### Note 4: Balanced Root `t_*` Can Exceed `T` in Initial-Time Balancing (Theorem 5, Theorem 8)

1. **Source location**: `prob4.tex`, Section 2.2, Theorem 5 (lines 614–662; formula at line 647) and Theorem 8 (lines 780–814; formula at line 808).
2. **Mathematical issue and counterexample**: Theorem 5 balances $\varepsilon^{t/(T + t + p/2)} = t$ by selecting $t_\varepsilon$ from the interval around the positive quadratic root $t_* = \frac{-b + \sqrt{b^2 + 4(b+1)(1 - \log\varepsilon)}}{2(1 - \log\varepsilon)}$ where $b = T + p/2 - 1$. For fixed $T = 1/2$, $s = 1$, and $\varepsilon = e^{-1}$, this quadratic gives $t_* = \sqrt{1/2} \approx 0.7071 > 1/2 = T$, lying outside $(0, T)$ (and in general $t_* \to 1$ as $\varepsilon \to 1^-$). Furthermore, line 808 in Theorem 8 omits the factor $(1 - 2\beta)$ inside the radical $\sqrt{b^2 + 4(b+1)(1 - \log\varepsilon)}$ despite using $A = 1 - (1 - 2\beta)\log\varepsilon$ in the denominator, so the literal radical fails to annihilate the balanced quadratic $(1 - (1 - 2\beta)\log\varepsilon) t^2 + b t - (b + 1) = 0$ for every $\varepsilon \in (0, 1)$ and $\beta \in (0, 1/2)$.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2109_02870.thm4_balanced_root_gt_T_disproof` and `Papers.arxiv_2109_02870.thm7_discriminant_typo_disproof` in [`Papers/arxiv_2109_02870/SectionOneTwoErrata.lean`](Papers/arxiv_2109_02870/SectionOneTwoErrata.lean).
4. **Sharp amended theorems**:
   - `Papers.arxiv_2109_02870.exists_time_balance_le` and `Papers.arxiv_2109_02870.thm4_repaired` in [`Papers/arxiv_2109_02870/SpectralCutoff.lean`](Papers/arxiv_2109_02870/SpectralCutoff.lean), and `Papers.arxiv_2109_02870.thm7_repaired` in [`Papers/arxiv_2109_02870/SpectralRegularization.lean`](Papers/arxiv_2109_02870/SpectralRegularization.lean), clamp the selected time to `min (T / 2) t_* ∈ (0, T)` and prove the exact logarithmic convergence rates (Eq. (2.8) and Eq. (2.15)) using the corrected discriminant $(A_0 + 1)^2 + 4 A_0 (1 - 2\beta)\log(\varepsilon^{-1})$.

---

### Note 5: Missing `e^{-t₀ λ_ε}` Factor in Modified Cutoff Formula (Eq. (2.11))

1. **Source location**: `prob4.tex`, Section 2.2.2, Eq. (2.11) (line 689).
2. **Mathematical issue and counterexample**: Compared to the true backward Duhamel formula Eq. (2.2) (`exp((T - t₀) λ_ε)` and `exp((s - t₀) λ_ε)`), line 689 prints `e^{T λ_ε}` and `e^{s λ_ε}`, dropping the factor $e^{-t_0 \lambda_\varepsilon}$. On $(0, 2\pi)$ with $t_0 = 1/2, T = 1, F = 0$, $u(\tau) = e^{-\tau}\mathbf{1}$ solves the forward heat equation with $u(1/2) = e^{-1/2}\mathbf{1}$, yet the literal Eq. (2.11) expression evaluates to $\mathbf{1} \ne u(1/2)$ for every cutoff $C_{\mathrm{cut}} \ge 1$ and fails to converge to $u(1/2)$ as $C_{\mathrm{cut}} \to \infty$.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2109_02870.eq2_11_missing_t0_erratum_disproof` in [`Papers/arxiv_2109_02870/SectionOneTwoErrata.lean`](Papers/arxiv_2109_02870/SectionOneTwoErrata.lean).
4. **Sharp amended formulation**:
   - `PeriodicBox.IsBackwardHeatCutMild` (`PaperLib/Analysis/Sobolev/PeriodicBox/BackwardHeat.lean`) uses the correct `(T - t₀)` and `(s - t₀)` exponential weights, under which `thm5_repaired_rate` and `thm7_repaired` in [`Papers/arxiv_2109_02870/SpectralRegularization.lean`](Papers/arxiv_2109_02870/SpectralRegularization.lean) establish the exact Case 2 rates.

---

### Note 6: Case 2 Missing Lower Bound `‖u‖_∞ ≤ M_ε` and Direct `(C₂)` Grönwall Growth (Theorem 6, Remark 7)

1. **Source location**: `prob4.tex`, Section 2.2.2, Theorem 6 (lines 699–725; specifically Eq. (2.12) at line 702 and line 722) and Remark 7 (lines 727–777; specifically line 741).
2. **Mathematical issue and counterexamples**:
   - **Missing `‖u‖_{L^∞} ≤ M_ε` lower bound**: Eq. (2.12) only imposes an upper bound $L(M_\varepsilon)^2 \le \frac{1}{2(t-T)}\log(\varepsilon^\beta)$ with $M_\varepsilon > 0$, without requiring $M_\varepsilon \ge \|u\|_{C([0, T]; L^\infty(\Omega))}$ so that $F_{M_\varepsilon}(u) = F(u)$ holds along the exact solution. Taking $F(w) = w$ ($L(R) \equiv 1$), constant solution $u \equiv 2\mathbf{1}$, and $M_\varepsilon \equiv 1$ satisfies Eq. (2.12) for all $\varepsilon \in (0, e^{-8})$ and $t \in (0, 1)$, yet the noiseless ($g_T = u(1)$) backward clamped solution $u_\varepsilon(\tau) = (e^{1-\tau} + 1)\mathbf{1}$ stays bounded away from $u(1/2) = 2\mathbf{1}$ by $(e^{1/2} - 1)\sqrt{2\pi} > 0$ uniformly in $\varepsilon$ and $C_{\mathrm{cut}} \ge 1$.
   - **Direct `(C₂)` Grönwall growth without two-stage bootstrap**: The proof on line 722 plugs $L(M_\varepsilon) = O(\sqrt{\log\varepsilon^{-1}})$ directly into the global backward Grönwall bound $\exp((T-t)L(M_\varepsilon))$. However, $\exp((T-t)L(M_\varepsilon))$ diverges to $+\infty$ as $\varepsilon \to 0^+$, and the unbootstrapped amplification/tail product $(T - t) L(M_\varepsilon) e^{-t C_\varepsilon} e^{(T - t) L(M_\varepsilon)}$ diverges even after dividing by $\varepsilon^{t(1-2\beta)/(T + t + s/2)}$.
   - **Budworm threshold note (Remark 7, line 741)**: For $F(u) = u(1-u) - u^2/(1+u^2)$ ($L(M) = 1 + 4M$), the admissibility interval for $M_\varepsilon > 0$ requires $\varepsilon < \exp(2(t - T)/\beta)$; at $\varepsilon \ge \exp(2(t - T)/\beta)$ the upper bound vanishes or turns non-positive.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2109_02870.thm5_missing_M_eps_lower_bound_disproof`, `Papers.arxiv_2109_02870.thm5_direct_C2_blowup_disproof`, and `Papers.arxiv_2109_02870.budworm_eps_threshold_sharpness` in [`Papers/arxiv_2109_02870/SectionOneTwoErrata.lean`](Papers/arxiv_2109_02870/SectionOneTwoErrata.lean).
4. **Sharp amended theorems**:
   - `Papers.arxiv_2109_02870.thm5_repaired_rate` and `Papers.arxiv_2109_02870.thm7_repaired` in [`Papers/arxiv_2109_02870/SpectralRegularization.lean`](Papers/arxiv_2109_02870/SpectralRegularization.lean) make `embeddingConst L s * M_u ≤ M_ε ε t` explicit and replace the single-shot Grönwall estimate by a two-stage backward bootstrap (`thm5_bootstrap` + `thm5_stage2` / `thm5_large_eps_bound`) first confining $\|u_\varepsilon(\tau) - u(\tau)\|_{H^s} \le 1$ on $[\tau_*, T]$ via $L_0 = L(C_{\mathrm{emb}}(M_u + 1))$ and then propagating across $[t, \tau_*]$ where $L(M_\varepsilon)(\tau_* - t) = O(1)$. `Papers.arxiv_2109_02870.rem_based_on_thm5_budworm` establishes the sharp budworm bound under $\varepsilon < \exp(2(t - T)/\beta)$.

---

### Note 7: Non-Monotone Blow-Up Under Eq. (3.1) and Clamped Derivative Vanishing (Theorem 9)

1. **Source location**: `prob4.tex`, Section 3, Eq. (3.1) (line 822) and Theorem 9 (lines 859–910).
2. **Mathematical issue and counterexamples**:
   - **Clamped derivative vanishing**: Theorem 9 works with the clamped function $F_{M_\varepsilon}$ (Eq. (2.10)) while applying Eq. (3.1) ($0 < L_0 \le \partial_w F_{M_\varepsilon}$). For any $M_\varepsilon > 0$, clamping forces $F_{M_\varepsilon}$ to be constant on $(-\infty, -M_\varepsilon]$ and $[M_\varepsilon, \infty)$, so $\partial_w F_{M_\varepsilon}(w) = 0$ outside $[-M_\varepsilon, M_\varepsilon]$, violating a positive lower derivative bound globally.
   - **Supremum non-monotonicity and unbounded iterates**: Eq. (3.1) literally only requires $0 < L_0 \le \sup_{|w| \le M} \partial_w F(w) \le L_1$, which permits negative slopes. Defining the explicit $C^1$ globally $10$-Lipschitz piecewise linear/quadratic nonlinearity `nonmonotoneCounterF` (slope $1$ near $0$ so $\sup_{|w|\le M} F'(w) \in [1, 10]$ for all $M \ge 0$, slope $-10$ for $w \ge 2$), on $(0, 2\pi)$ ($s = 1, t = 1/2, T = 1, C = 2, K = \max(\bar{\gamma}_\varepsilon(t) L_1, e^{T C_\varepsilon}), g_T^\varepsilon = 100\mathbf{1}$), the iterates `iterSol` blow up linearly to $+\infty$ in $H^1(0, 2\pi)$ both without clamping and for arbitrarily large clamping thresholds $M_\varepsilon \ge 1$.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2109_02870.cutoff_nonmonotone_zero_deriv` and `Papers.arxiv_2109_02870.thm9_nonmonotone_blowup_disproof` in [`Papers/arxiv_2109_02870/IterativeErrata.lean`](Papers/arxiv_2109_02870/IterativeErrata.lean).
4. **Sharp amended theorem**:
   - `Papers.arxiv_2109_02870.thm9_repaired` in [`Papers/arxiv_2109_02870/IterativeScheme.lean`](Papers/arxiv_2109_02870/IterativeScheme.lean) assumes global monotonicity and global $L_1$-Lipschitz continuity of $F_{\mathrm{cut}}$ (matching the true co-coercive regime on $[0, T]$ when monotonicity holds on $[-M_\varepsilon, M_\varepsilon]$) and proves boundedness in $H^s(\Omega)$ uniformly in the iteration index $r$ for fixed $t \in (0, T)$, cutoff parameter $C > 0$, and terminal data $g_T^\varepsilon$ (dropping the source manuscript's unprovable uniformity in $N$ and $\varepsilon$).

---

### Note 8: Iterative Contraction, Parameter Dependence, Limit Identification, and Cesàro Rate (Theorem 10, Eq. (3.7))

1. **Source location**: `prob4.tex`, Section 3, Theorem 10 (lines 932–1035; specifically Eq. (3.7) at line 990, line 940, lines 1018–1021, and line 947).
2. **Mathematical issues and counterexamples**:
   - **(8a) Failure of unweighted $H^s$ step contraction (Eq. (3.7))**: Because Theorem 10 pulls spectral projections through $F_{M_\varepsilon}$ on line 975, harmonic generation in high-order Sobolev norms expands the unweighted $H^s$-norm. Taking `cubicMonotoneCounterF` ($C^1$, globally monotone and $2$-Lipschitz with $1 \le F' \le 2$ everywhere on $\mathbb{R}$, equal to $w + w^3/3$ on $[-1, 1]$) on $H^{16}(0, 2\pi)$ ($t = 1/2, T = 1, C = 10, g_T^\varepsilon = \frac{K+1}{2e}(\cos x)$), $u^1(x) = \cos x$ excites Fourier mode $k = 3$ ($1 + 3^2 = 10 \le C$) via $(u^1)^3$, yielding $\|u^2 - u^1\|_{H^{16}} > \|u^1 - u^0\|_{H^{16}}$ and contradicting $\|u^{r+1} - u^r\|_{H^s} \le \bar{\mu}\|u^r - u^{r-1}\|_{H^s}$ for every $\bar{\mu} \in (0, 1)$.
   - **(8b) No $\varepsilon$-independent $\bar{\mu} \in (0, 1)$ (`prob4.tex:940`)**: The true contraction rate $K / (K + 1) \to 1$ as $C_\varepsilon \to \infty$ ($\varepsilon \to 0^+$) because $K \ge e^{T C_\varepsilon}$. On $(0, 2\pi)$ with $F = \mathrm{id}$, $u_\varepsilon \equiv \mathbf{1}$ is the exact backward solution, yet no $\bar{\mu} \in (0, 1)$ and $C_0 > 0$ can bound $\|u_\varepsilon^{r, n} - u_\varepsilon(t_n)\|_{H^1} \le C_0 \bar{\mu}^r$ uniformly in $C_{\mathrm{cut}} \ge 1$ or along `cutoffParamCase2` as $\varepsilon \to 0^+$.
   - **(8c) Mismatch between frozen-Duhamel limit $\bar{u}_\varepsilon^n$ and continuous mild solution $u_\varepsilon(t_n)$ (`prob4.tex:1018-1021`)**: The semi-discrete scheme Eq. (3.2) evaluates $F_{M_\varepsilon}$ at $u_\varepsilon^{r, n}$ (frozen at time $t_n$) rather than at $u_\varepsilon(\tau)$ along $[t_n, T]$. For $F(w) = 2 w$ on $(0, 2\pi)$ ($t = 1/2, T = 1, g_T^\varepsilon = \mathbf{1}$), $u_\varepsilon(\tau) = e^{\tau - 1}\mathbf{1}$ solves `IsBackwardHeatCutMild`, whereas `iterSol` converges to $\bar{u}_\varepsilon = \frac{e^{1/2}}{2 e^{1/2} - 1}\mathbf{1} \ne u_\varepsilon(1/2)$.
   - **(8d) Failure of super-exponential Cesàro rate $C(\bar{\mu}/R)^R$ (`prob4.tex:947, 1031`)**: Even when $\bar{u}_\varepsilon^n = u_\varepsilon(t_n)$ (e.g. $F = \mathrm{id}$ and $u_\varepsilon \equiv \mathbf{1}$), a non-zero geometric tail $1 - q^r$ has Cesàro average error $\frac{1}{R}\sum_{r=0}^R (q^r - \dots) \sim c / R$, strictly exceeding $C_0 (\bar{\mu}/R)^R$ for large $R$.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2109_02870.thm10_step_contraction_erratum_disproof`, `Papers.arxiv_2109_02870.thm10_eps_independent_mu_disproof`, `Papers.arxiv_2109_02870.thm10_limit_mismatch_disproof`, and `Papers.arxiv_2109_02870.thm10_cesaro_rate_disproof` in [`Papers/arxiv_2109_02870/IterativeErrata.lean`](Papers/arxiv_2109_02870/IterativeErrata.lean).
4. **Sharp amended theorem**:
   - `Papers.arxiv_2109_02870.thm10_repaired` in [`Papers/arxiv_2109_02870/IterativeScheme.lean`](Papers/arxiv_2109_02870/IterativeScheme.lean) proves under standard Lean axioms via Baillon–Haddad co-coercivity (`monotone_lipschitz_cocoercive`) in the $\gamma_\varepsilon^{-1/2}$-weighted $L^2$ norm (`invSqrtGammaOp`) that `iterSol` converges geometrically with rate $\mu = K / (K + 1) \in (0, 1)$ to the unique semi-discrete Duhamel fixed point $\bar{u}_\varepsilon^n$, and its Cesàro mean converges to $\bar{u}_\varepsilon^n$ at the sharp $O(1 / R)$ rate (`norm_cesaroMean_sub_le_of_geometric`).

---

### Note 9: Combined Error Bound Discrepancy in Corollary 11

1. **Source location**: `prob4.tex`, Section 3, Corollary 11 (lines 1036–1042).
2. **Mathematical issue and counterexample**: Combining Theorem 6 and Theorem 10, Corollary 11 claims $\|u_\varepsilon^{r, n} - u(\cdot, t_n)\|_{H^p} \le C(\bar{\mu}^r + \varepsilon^{t_n (1-2\beta)/(T + t_n + p/2)})$ without accounting for the persistent time-discretization discrepancy $\|\bar{u}_\varepsilon^n - u_\varepsilon(\cdot, t_n)\|_{H^p}$ (Note 8c) or the $\varepsilon$-dependence of $\mu_\varepsilon = K/(K+1)$ (Note 8b). On $(0, 2\pi)$ ($d = 1, s = 1, T = 1, N = 2, n = 1, t_1 = 1/2$) with $F(w) = 2 w$, $u(\tau) = e^{\tau - 1}\mathbf{1}$, exact noiseless data $g_T^\varepsilon = u(1)$, $\beta = 1/4$, $\varepsilon_0 = e^{-40}$, and $M_\varepsilon \equiv 10$, every hypothesis of `thm5_repaired_rate` and `thm10_repaired` holds, yet for every $C > 0$ and $\bar{\mu} \in (0, 1)$ there exist $\varepsilon \in (0, \varepsilon_0)$ and $R_0 \in \mathbb{N}$ such that $\|u_\varepsilon^{r, 1} - u(t_1)\|_{H^1} > C(\bar{\mu}^r + \varepsilon^{t_1(1-2\beta)/(T+t_1+1/2)})$ for all $r \ge R_0$.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2109_02870.cor2_erratum_disproof` in [`Papers/arxiv_2109_02870/CombinedConvergence.lean`](Papers/arxiv_2109_02870/CombinedConvergence.lean).
4. **Sharp amended theorem**:
   - `Papers.arxiv_2109_02870.cor2_repaired` in [`Papers/arxiv_2109_02870/CombinedConvergence.lean`](Papers/arxiv_2109_02870/CombinedConvergence.lean) proves the exact combined bound $\|u_\varepsilon^{r, n} - u(t_n)\|_{H^s} \le C_{\mathrm{geom}} (K/(K+1))^r + \|\bar{u}_\varepsilon^n - u_\varepsilon(t_n)\|_{H^s} + C_5 \varepsilon^{t_n(1-2\beta)/(T + t_n + s/2)}$ together with the quantitative discretization-error estimate $\|\bar{u}_\varepsilon^n - u_\varepsilon(t_n)\|_{H^s} \le C_{\mathrm{cut}}^{s/2} \bar{\gamma}(t_n, T, C_{\mathrm{cut}}) L_1 M_{\mathrm{osc}}$ (and $\bar{u}_\varepsilon^n = u_\varepsilon(t_n)$ when $L_1 = 0$).

---

### Note 10: Negative-Domain Restriction in Michaelis–Menten Remark (Remark 12)

1. **Source location**: `prob4.tex`, Section 3, Remark 12 (lines 1044–1055).
2. **Mathematical issue and counterexample**: Line 1053 asserts $\sup_{|w| \le M} \frac{ab}{(b+w)^2} \in [\frac{ab}{(b+M)^2}, \frac{a}{b}]$ for the Michaelis–Menten law $F(u) = a u / (b + u)$ ($a, b > 0$) on symmetric intervals $|w| \le M$. Taking $a = 1, b = 2, M = 1$, at $w = -1 \in [-1, 1]$ we get $F'(-1) = \frac{2}{(2 - 1)^2} = 2 > \frac{1}{2} = \frac{a}{b}$ (and at $w = -b$ the denominator vanishes whenever $M \ge b$).
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2109_02870.michaelis_menten_neg_domain_disproof` in [`Papers/arxiv_2109_02870/IterativeErrata.lean`](Papers/arxiv_2109_02870/IterativeErrata.lean).
4. **Sharp amended theorem**:
   - `Papers.arxiv_2109_02870.rem_michaelis_menten` in [`Papers/arxiv_2109_02870/IterativeScheme.lean`](Papers/arxiv_2109_02870/IterativeScheme.lean) proves the exact bounds on the nonnegative concentration interval $w \in [0, M]$ (`MonotoneOn` on `[0, ∞)` and `(a / b)`-Lipschitz continuity on `[0, M]`).

---

### Note 11: Data-Distance Guard in Conditional Stability (Corollary 4)

1. **Source location**: `prob4.tex`, Section 2.2.1, Corollary 4 (unlabeled corollary following Theorem 3, lines 581–593).
2. **Mathematical observation**: Corollary 4 states a Hölder conditional stability estimate $\|\tilde{u}(\cdot, t) - \bar{u}(\cdot, t)\|_{H^p(\Omega)} \le C \|\tilde{g}_T - \bar{g}_T\|_{L^2(\Omega)}^{t/(T + t + p/2)}$ for two solutions of Eq. (2.1) at the $\varepsilon$-dependent cutoff parameter `cutoffParamCase1`. Because the fixed-cutoff Lipschitz stability factor grows exponentially with $C_\varepsilon$ as $C_\varepsilon^{s/2} e^{(T - t)(C_\varepsilon + L_F)}$, converting the amplified data perturbation $e^{(T - t) C_\varepsilon} \|\tilde{g}_T - \bar{g}_T\|_{L^2(\Omega)}$ into the Hölder power of $\varepsilon$ (when $C_\varepsilon$ is chosen from $\varepsilon$) requires the data-distance guard $\|g_{T,1} - g_{T,2}\|_{L^2(\Omega)} \le \varepsilon$.
3. **Formalization choice**: `Papers.arxiv_2109_02870.cor1_repaired` in [`Papers/arxiv_2109_02870/SpectralCutoff.lean`](Papers/arxiv_2109_02870/SpectralCutoff.lean) proves both (i) the unconditional fixed-cutoff Lipschitz stability bound for arbitrary terminal data $g_{T,1}, g_{T,2} \in L^2(\Omega)$ (Part 1), and (ii) the Hölder conditional stability estimate at `cutoffParamCase1` under the explicit guard $\|g_{T,1} - g_{T,2}\|_{L^2(\Omega)} \le \varepsilon$ (Part 2, absorbing the explicit Gevrey/Lipschitz denominator into $C$).

---

### Note 12: Gevrey Index Shift Between Section 1.2 ($\theta = 1/2$) and Section 2.1 ($\theta = 1$)

1. **Source location**: `prob4.tex`, Section 1.2 (lines 142–154 and Theorem 2, lines 162–176) versus Section 2.1 (lines 393–400) and Section 2.2 (Theorems 3, 5, 6, 8).
2. **Mathematical observation**: Section 1.2 defines the Gevrey class $G_\sigma^{p/2} = \mathcal{D}(\mathcal{A}^{p/2} e^{\sigma \mathcal{A}^{1/2}})$ with spectral weight $e^{2\sigma (1 + |j|^2)^{1/2}}$ (half-Gevrey index $\theta = 1/2$, matching the forward analyticity result in Theorem 2). Section 2.1 then switches to the stronger spectral weight $e^{2\sigma \lambda}$ (Gevrey index $\theta = 1$, i.e. $\mathcal{D}(\mathcal{A}^{p/2} e^{\sigma \mathcal{A}})$), which is the weight used in Theorem 3's proof to obtain the tail decay $e^{-2 C_\varepsilon t} \|u(\cdot, t)\|_{G_t^{p/2}}^2$ matching the backward heat amplification $e^{2(T-t)C_\varepsilon}$. In addition, the initial-time balancing arguments in Theorems 5 and 8 apply the interior convergence rate uniformly over $t_\varepsilon \in (0, T)$, which requires a uniform-in-time Gevrey bound $M_G$ on $\|u(\cdot, t)\|_{G_t^{p/2}}$ for $t \in (0, T)$.
3. **Formalization choice**: Each module matches the exact functional-analytic setting of its source section: `Papers.arxiv_2109_02870.thm_forward_repaired` in [`Papers/arxiv_2109_02870/ForwardProblem.lean`](Papers/arxiv_2109_02870/ForwardProblem.lean) proves the $\theta = 1/2$ half-Gevrey regularity of Theorem 2, while `thm3_repaired_rate`, `cor1_repaired`, `thm4_repaired` in [`Papers/arxiv_2109_02870/SpectralCutoff.lean`](Papers/arxiv_2109_02870/SpectralCutoff.lean) and `thm5_repaired_rate`, `thm7_repaired` in [`Papers/arxiv_2109_02870/SpectralRegularization.lean`](Papers/arxiv_2109_02870/SpectralRegularization.lean) state the Section 2 convergence theorems under the Section 2.1 $\theta = 1$ Gevrey regularity with an explicit uniform-in-time bound $M_G$.

## Source & Attribution

- **Title**: *Convergence of a spectral regularization of a time-reversed reaction-diffusion problem with high-order Sobolev-Gevrey smoothness*
- **Author(s)**: Vo Anh Khoa
- **Copyright**: Copyright © 2023 Vo Anh Khoa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.02870 (`arXiv:2109.02870`); DOI: https://doi.org/10.1016/j.jmaa.2022.126666; Journal of Mathematical Analysis and Applications (published 2023-02-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope, Carriers & Reusable Foundations

Every formalizable theorem, proposition, corollary, and mathematical remark in `prob4.tex` is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`; zero
`sorry`, zero custom axioms). All paper declarations live strictly inside
`namespace Papers.arxiv_2109_02870`, stated directly on canonical Hilbert-space and periodic-box
Sobolev–Gevrey carriers:

- **`Mathlib` & `TauCeti`**: Hilbert inner-product spaces, Bochner and interval integrability
  (`MeasureTheory.Lp`, `intervalIntegral`), Hilbert `lp ℂ 2` Fourier frames, and Banach
  fixed-point infrastructure.
- **`PaperLib.Analysis.InnerProductSpace.VariationalSource`**: Index functions and concave index
  functions (`InnerProductSpace.IsIndexFunction`, `InnerProductSpace.IsConcaveIndexFunction`),
  variational source conditions (`InnerProductSpace.IsVariationalSourceCond`), the
  Hohage–Weidling orthogonal projection characterization (`isVariationalSourceCond_of_proj_norm`),
  Tikhonov regularization rates (`norm_sub_le_of_isMinOn_isVariationalSourceCond`,
  `exists_alpha_norm_sub_le_of_hasDerivAt`), and infinite-dimensional `lp 2` witnesses.
- **`PaperLib.Analysis.Sobolev.PeriodicBox.{Basic,Embedding,Schrodinger,SpectralCut,Gevrey,Volterra,BackwardHeat,PowerSeries,Parabolic}`**:
  Periodic Sobolev–Gevrey Hilbert scales $H_\#^s(\Omega)$ and $G_\sigma^r(\Omega)$, $L^\infty$
  algebra and composition bounds for $s > d/2$, spectral cut-off projections (`spectralCutProjReal`),
  heat and truncated backward heat semigroups, mild backward/forward Duhamel formulations
  (`IsForwardHeatMild`, `IsBackwardHeatCutMild`, `norm_sub_backwardHeatCut_le`), two-space
  nonlinear Volterra contractions, and local half-Gevrey real-analytic forward PDE solvability
  (`exists_local_halfGevrey_forwardHeatMild`).

## File Inventory & Source Correspondence

| Module (`Papers.arxiv_2109_02870.*`) | Paper Source | Key Results Formalized |
| --- | --- | --- |
| [`ForwardProblem.lean`](Papers/arxiv_2109_02870/ForwardProblem.lean) | `prob4.tex` (§1.1–1.2) | `cubeA`/`cubeB`, `IsForwardHeatWeak`, `thm_forward_repaired` (Theorem 2), weak sign counterexample (`thm_forward_erratum_disproof`) |
| [`ReactionModels.lean`](Papers/arxiv_2109_02870/ReactionModels.lean) | `prob4.tex` (§1.1–1.2) | Four ecological/kinetic reaction laws (`vonBertalanffyLaw`, `gompertzLaw`, `dePillisRadunskayaLaw`, `arrheniusLaw`, `rem_one_models`, Remark 1 & Eq. (1.7)) and `forward_joint_witness` |
| [`SpectralCutoff.lean`](Papers/arxiv_2109_02870/SpectralCutoff.lean) | `prob4.tex` (§2.1–2.2.1) | `cutoffNonlinear` + API, `forwardTimeMap`/`forwardHeatMap`, linear VSC (`thm3_linear_vsc`), endpoint Gevrey continuity, Case 1 `thm3_repaired_rate` (Theorem 3), stability (`cor1_repaired`, Corollary 4), initial-time `thm4_repaired` (Theorem 5) |
| [`SpectralRegularization.lean`](Papers/arxiv_2109_02870/SpectralRegularization.lean) | `prob4.tex` (§2.2.2) | `cutoffParamCase2`, two-stage backward bootstrap, Case 2 `thm5_repaired_rate` (Theorem 6), `thm7_repaired` (Theorem 8), spruce-budworm `rem_based_on_thm5_budworm` & multi-species mass-action `massActionF`/`massActionReal`/`rem_based_on_thm5_multispecies` (Remark 7) |
| [`IterativeScheme.lean`](Papers/arxiv_2109_02870/IterativeScheme.lean) | `prob4.tex` (§3) | `timeGrid`, `gammaCoeff`, `gammaBar`, `stabConst`, `backwardDuhamelOp`, `iterSol`, `cesaroMean`, weighted `invSqrtGammaOp` co-coercive contraction, `thm9_repaired` (Theorem 9), `thm10_repaired` (Theorem 10), `rem_michaelis_menten` (Remark 12), `thm10_repaired_witness` |
| [`IterativeErrata.lean`](Papers/arxiv_2109_02870/IterativeErrata.lean) | `prob4.tex` (§3 formalization notes) | Disproofs of clamping lower-deriv claim (`cutoff_nonmonotone_zero_deriv`), non-monotone Eq. (3.1) blowup (`thm9_nonmonotone_blowup_disproof`), unweighted `H^{16}` step non-contraction, `ε`-dependent `μ`, frozen-vs-continuous limit mismatch, `O(1/R)` Cesàro sharpness, negative-domain Michaelis–Menten |
| [`SectionOneTwoErrata.lean`](Papers/arxiv_2109_02870/SectionOneTwoErrata.lean) | `prob4.tex` (§1–2 formalization notes) | Symmetric-interval disproofs (Gompertz, de Pillis–Radunskaya, Arrhenius), Case 1 `(C₂)` commutation & `L²` Grönwall disproofs, missing `e^{-t₀ λ_ε}` in Eq. (2.11), missing `‖u‖_∞ ≤ M_ε` & unbootstrapped `(C₂)` blowup, Theorem 5 / Theorem 8 quadratic discrepancies, Tikhonov power rate & multi-species component bridge |
| [`CombinedConvergence.lean`](Papers/arxiv_2109_02870/CombinedConvergence.lean) | `prob4.tex` (§3 Corollary 11) | `cor2_erratum_disproof`, sharp `cor2_repaired` with discretization discrepancy bound, joint intended-domain witnesses (`section2_case1_joint_witness`, `section2_3_nonlinear_joint_witness`, `budworm_joint_witness`) |
| [`Papers/arxiv_2109_02870.lean`](Papers/arxiv_2109_02870/) | Top-level export | Re-exports all 8 submodules cleanly |

## Formalization Context

- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero
  `sorry`, zero custom axioms.
- **Mechanical Verification**: Built and checked cleanly via `lake build`,
  `lake exe runLinter --no-build`,
  `lake exe module-system Papers.arxiv_2109_02870`, and
  `lake exe axioms --module Papers.arxiv_2109_02870`.
- **Formalization notes**: Twelve formalization notes (ten statement and domain-restriction
  discrepancies in `prob4.tex` with compiling Lean counterexamples and sharp amended theorems,
  plus two hypothesis/convention clarifications) are documented in `## Formalization Notes`.

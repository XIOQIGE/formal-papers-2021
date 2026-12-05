# Learning Semantics: An Opportunity for Effective 6G Communications

Lean 4 formalization of the mathematical model, information-theoretic objectives, Transformer-based
end-to-end architecture, adaptive symbol allocation scheme, and cross-language semantic ambiguity
bounds from Mohamed Sana and Emilio Calvanese Strinati, *"Learning Semantics: An Opportunity for
Effective 6G Communications"* (`arXiv:2110.08049v1`).

## Formalization Notes

Three compiled statements in `arXiv:2110.08049v1` (`main.tex`) contain mathematical
discrepancies that are documented with exact source citations, Lean counterexamples, and repaired
theorems in [Formalization Notes](#formalization-notes):

1. **Eq. (5) (``, `main.tex:178`)**: The expanded integral writes
   $\log(q_\vartheta(m \mid y) / p_\theta(m \mid y))$ instead of
   $\log(p_\theta(m \mid y) / q_\vartheta(m \mid y))$, negating $\mathrm{EKL}_{\theta, \vartheta}$
   (`Papers.arxiv_2110_08049.erratum_eq5_inverted_log_sign_counterexample`).
2. **Lemma 2 (``, Eq. (10), ``, `main.tex:208-217`)**: Even for
   deterministic encoders $x = f_\theta(m)$, the exact cross-entropy decomposition is
   $\mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} = H_\theta(X) + H_\theta(M \mid X) -
   I_\theta(X; Y) + \mathrm{EKL}_{\theta, \vartheta}$, omitting the semantic ambiguity term
   $H_\theta(M \mid X)$ (and for general stochastic encoders adding
   $I_\theta(X; Y \mid M) - H_\theta(X \mid M)$)
   (`Papers.arxiv_2110_08049.erratum_lemma2_missing_ambiguity_counterexample`).
3. **Lemma 3 (``, Eq. (11), `main.tex:220-229`) and Remark 1 (`main.tex:233-236`)**:
   The upper bound $\mathcal{L}_{\theta, \vartheta}^{\alpha, \beta} \le
   \mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} - \alpha I_\theta(X; Y)$ holds for all
   $\beta \le 1$, with exact nonnegative slack
   $H_\theta(M \mid X) + I_\theta(X; Y \mid M) + (1 - \beta)\mathrm{EKL}_{\theta, \vartheta}$;
   equality requires $H_\theta(M \mid X) = 0$, $I_\theta(X; Y \mid M) = 0$, and
   $(1 - \beta)\mathrm{EKL}_{\theta, \vartheta} = 0$ rather than $\beta = 1$ and
   $H_\theta(X \mid M) = 0$, and at $(\alpha, \beta) = (0, 1)$ one has
   $\mathcal{L}_{\theta, \vartheta}^{0, 1} = \mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} -
   H_\theta(M \mid X) - I_\theta(X; Y \mid M)$ rather than
   $\mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} - H_\theta(X \mid M)$
   (`Papers.arxiv_2110_08049.erratum_lemma3_equality_and_proof_counterexample`).

This document records mathematical statement discrepancies and routine formalization clarifications
identified while formalizing Mohamed Sana and Emilio Calvanese Strinati, *"Learning Semantics:
An Opportunity for Effective 6G Communications"* (`main.tex`,
`arXiv:2110.08049v1`, compiled text up to `\end{document}` at line 418). Every discrepancy below
is accompanied by a compiling Lean 4 counterexample on genuine probability mass functions and
channels satisfying all standing assumptions of the paper, together with the amended theorem.

### Note

### 1. Inverted Log-Ratio in Expanded Expected KL Divergence (`Section II.B`, Eq. (5), ``, `main.tex:178`)

- **Source statement (`arXiv:2110.08049v1`, `main.tex:176-179`)**:
  $$\mathrm{EKL}_{\theta, \vartheta} = \mathbb{E}_y\bigl\{\mathrm{KL}(p_\theta(m \mid y) \,\|\, q_\vartheta(m \mid y))\bigr\} = \sum_{m \in \mathcal{M}_r} \int_y p_\theta(y)\, p_\theta(m \mid y) \log\left(\frac{q_\vartheta(m \mid y)}{p_\theta(m \mid y)}\right) \mathrm{d}y.$$
- **Note**: Line 177 defines $\mathrm{EKL}_{\theta, \vartheta}$ as the expected forward
  Kullback–Leibler divergence $\mathrm{KL}(p_\theta(\cdot \mid y) \,\|\, q_\vartheta(\cdot \mid y)) \ge 0$,
  which requires $\log(p_\theta(m \mid y) / q_\vartheta(m \mid y))$ in the expectation with respect
  to $p_\theta(m, y) = p_\theta(y) p_\theta(m \mid y)$. Line 178 writes the reciprocal ratio
  $q_\vartheta(m \mid y) / p_\theta(m \mid y)$ inside the logarithm, negating the expression to
  $-\mathrm{EKL}_{\theta, \vartheta} \le 0$.
- **Lean counterexample**:
  `Papers.arxiv_2110_08049.erratum_eq5_inverted_log_sign_counterexample` in
  [`SemanticLoss.lean`](Papers/arxiv_2110_08049/SemanticLoss.lean) constructs a uniform source prior
  `pM := PMF.uniformFintype Bool`, a noiseless channel `We2e := fun b ↦ PMF.pure b`, and a
  full-support decoder `qDec` assigning probabilities `3 / 4` to `false` and `1 / 4` to `true`,
  and proves:
  $$\sum_{m, y} p_\theta(m, y) \log\left(\frac{q_\vartheta(m \mid y)}{p_\theta(m \mid y)}\right) = -\mathrm{EKL}_{\theta, \vartheta} < 0 < \mathrm{EKL}_{\theta, \vartheta}.$$
- **Amended formalization**: `Papers.arxiv_2110_08049.expectedKL` (`expectedKL_eq_sum`,
  `expectedKL_eq_joint_sum`, `expectedKL_nonneg`, `expectedKL_eq_zero_iff`) uses the forward
  log-ratio $\log(p_\theta(m \mid y) / q_\vartheta(m \mid y))$.

### 2. Omitted Semantic Ambiguity Term in Cross-Entropy Decomposition (`Section II.D`, Lemma 2, ``, Eq. (10), ``, `main.tex:208-217`)

- **Source statement (`arXiv:2110.08049v1`, `main.tex:208-217`)**:
  Assuming $\mathcal{M}_t = \mathcal{M}_r = \mathcal{M}$, Lemma 2 (Eq. (10)) states
  $$\mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} = H_\theta(X) - I_\theta(X; Y) + \mathrm{EKL}_{\theta, \vartheta},$$
  with proof sketch invoking $p_\theta(y \mid m) = \int_x p(y \mid x)\,\delta(x - f_\theta(m))\,\mathrm{d}x$
  (a deterministic encoder $x = f_\theta(m)$).
- **Note**: By the chain rule of entropy and Kullback–Leibler divergence, the cross-entropy
  loss decomposes for any channel $M \to Y$ as
  $$\mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} = H_\theta(M \mid Y) + \mathrm{EKL}_{\theta, \vartheta} = H_\theta(M) - I_\theta(M; Y) + \mathrm{EKL}_{\theta, \vartheta}.$$
  For a deterministic encoder $x = f_\theta(m)$ (where semantic redundancy $H_\theta(X \mid M) = 0$
  and $I_\theta(X; Y \mid M) = 0$), one has $H_\theta(M) = H_\theta(X) + H_\theta(M \mid X)$ and
  $I_\theta(M; Y) = I_\theta(X; Y)$, so the exact identity is
  $$\mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} = H_\theta(X) + H_\theta(M \mid X) - I_\theta(X; Y) + \mathrm{EKL}_{\theta, \vartheta}.$$
  Lemma 2 omits the semantic ambiguity term $H_\theta(M \mid X)$, which vanishes if and only if
  $f_\theta$ is injective on $\mathrm{supp}(p_{\mathcal{M}})$. For a general stochastic encoder
  $p_\theta(x \mid m)$ forming a Markov chain $M \to X \to Y$, the general identity is
  $$\mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} = H_\theta(X) + H_\theta(M \mid X) - H_\theta(X \mid M) - I_\theta(X; Y) + I_\theta(X; Y \mid M) + \mathrm{EKL}_{\theta, \vartheta}.$$
- **Lean counterexample**:
  `Papers.arxiv_2110_08049.erratum_lemma2_missing_ambiguity_counterexample` in
  [`SemanticLoss.lean`](Papers/arxiv_2110_08049/SemanticLoss.lean) takes a uniform source on `Bool`, a constant
  deterministic encoder $f(m) = \mathrm{false}$, a noiseless channel, and a uniform full-support
  decoder, proving
  $$\mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} = \log 2 > 0 \qquad\text{whereas}\qquad H_\theta(X) - I_\theta(X; Y) + \mathrm{EKL}_{\theta, \vartheta} = 0.$$
- **Amended formalization**: `Papers.arxiv_2110_08049.crossEntropyLoss_eq_general` (general
  stochastic encoders), `Papers.arxiv_2110_08049.crossEntropyLoss_det_eq` (deterministic
  encoders), `Papers.arxiv_2110_08049.crossEntropyLoss_det_eq_paper_iff`, and
  `Papers.arxiv_2110_08049.crossEntropyLoss_det_eq_paper_iff_injOn`.

### 3. Equality Characterization and Proof Identity in the Semantic Loss Upper Bound (`Section II.D`, Lemma 3, ``, Eq. (11), `main.tex:220-229`, and Remark 1, `main.tex:233-236`)

- **Source statement (`arXiv:2110.08049v1`, `main.tex:220-229`)**:
  For $\alpha \ge 0$ and $0 \le \beta \le 1$, Lemma 3 (Eq. (11)) states
  $$\mathcal{L}_{\theta, \vartheta}^{\alpha, \beta} \le \mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} - \alpha I_\theta(X; Y),$$
  and claims: *"In particular, equality holds if $\beta = 1$ and if there is no semantic redundancy
  at the source"*, with proof: *"The proof follows by noting that
  $\mathcal{L}_{\theta, \vartheta}^{\alpha = 0, \beta = 1} = \mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} - H_\theta(X \mid M)$
  and that $H_\theta(X \mid M) \ge 0$."*
- **Note**: Substituting the exact cross-entropy decomposition into
  $\mathcal{L}_{\theta, \vartheta}^{\alpha, \beta} = I_\theta(X; M) - (1 + \alpha) I_\theta(X; Y) + \beta \mathrm{EKL}_{\theta, \vartheta}$
  yields the exact nonnegative slack identity for all $\alpha \in \mathbb{R}$ and $\beta \le 1$:
  $$\bigl(\mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} - \alpha I_\theta(X; Y)\bigr) - \mathcal{L}_{\theta, \vartheta}^{\alpha, \beta} = H_\theta(M \mid X) + I_\theta(X; Y \mid M) + (1 - \beta)\mathrm{EKL}_{\theta, \vartheta} \ge 0.$$
  Thus the inequality $\mathcal{L}_{\theta, \vartheta}^{\alpha, \beta} \le \mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} - \alpha I_\theta(X; Y)$
  indeed holds for all $\beta \le 1$, and Remark 1's surrogate minimization guarantees the upper
  bound across the feasible parameter set. However:
  1. At $(\alpha, \beta) = (0, 1)$, the exact relation is
     $\mathcal{L}_{\theta, \vartheta}^{0, 1} = \mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} - H_\theta(M \mid X) - I_\theta(X; Y \mid M)$,
     not $\mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} - H_\theta(X \mid M)$.
  2. Equality holds if and only if $H_\theta(M \mid X) = 0$, $I_\theta(X; Y \mid M) = 0$, and
     $(1 - \beta)\mathrm{EKL}_{\theta, \vartheta} = 0$, rather than whenever $\beta = 1$ and
     $H_\theta(X \mid M) = 0$.
- **Lean counterexample**:
  `Papers.arxiv_2110_08049.erratum_lemma3_equality_and_proof_counterexample` in
  [`SemanticLoss.lean`](Papers/arxiv_2110_08049/SemanticLoss.lean) uses the uniform `Bool` setup with constant
  deterministic encoder $f(m) = \mathrm{false}$ and $(\alpha, \beta) = (0, 1)$, proving that
  semantic redundancy vanishes ($H_\theta(X \mid M) = 0$) yet
  $$\mathcal{L}_{\theta, \vartheta}^{0, 1} = 0 < \log 2 = \mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} - 0 \cdot I_\theta(X; Y) \qquad\text{and}\qquad \mathcal{L}_{\theta, \vartheta}^{0, 1} = 0 \ne \log 2 = \mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} - H_\theta(X \mid M).$$
- **Amended formalization**: `Papers.arxiv_2110_08049.semanticRepresentationLoss_gap_eq`,
  `Papers.arxiv_2110_08049.semanticRepresentationLoss_le_ce_sub_mul_mi`,
  `Papers.arxiv_2110_08049.semanticRepresentationLoss_eq_ce_sub_mul_mi_iff`,
  `Papers.arxiv_2110_08049.semanticRepresentationLoss_det_eq_ce_sub_mul_mi_iff`, and Remark 1
  global optimality theorems
  `Papers.arxiv_2110_08049.semanticRepresentationLoss_le_of_upperBound_min` and
  `Papers.arxiv_2110_08049.isMinOn_semanticRepresentationLoss_of_gap_zero`.

### Formalization Clarifications

The following points reflect routine mathematical conventions made explicit during formalization
rather than differences from the source text:

- **Continuous vs. discrete Dirac notation (`Section II.A`, Eq. (1))**: Eq. (1) uses Dirac delta
  notation $\delta(x - f_\theta(m))$ across both discrete and continuous spaces; we formalize both
  the discrete `PMF` pushforward (`Papers.arxiv_2110_08049.encoderSymbolPMF`) and the
  measurable-space `Measure` pushforward (`Papers.arxiv_2110_08049.encoderSymbolMeasure`).
- **Information units (`Section II` vs. `Section III.B`, Eq. (13))**: Section II uses natural
  logarithms (`\log`, nats), whereas Eq. (13) labels $R = I_\theta(X; Y) / T_s$ in `(bits/s)`.
  We formalize mutual information in nats (`Papers.arxiv_2110_08049.channelMutualInfoNat`,
  `Papers.arxiv_2110_08049.encoderMutualInfo`) alongside base-2 mutual information in bits
  (`Papers.arxiv_2110_08049.encoderMutualInfoBits`).
- **Data Processing direction for $M \to X \to Y$ (`Section II.C`)**: For a Markov chain
  $M \to X \to Y$, Data Processing gives $I(M; Y) \le I(X; Y)$ and $I(M; Y) \le I(M; X)$
  unconditionally, whereas $I(X; Y) \le I(M; X)$ holds when $H_\theta(X \mid M) = 0$
  (`Papers.arxiv_2110_08049.channelMutualInfoNat_le_encoderMutualInfo_of_redundancy_zero`).
- **Circularly symmetric complex AWGN covariance (`Section III.A`, `main.tex:269`)**: Under the
  standard convention $\mathbf{n} \sim \mathcal{CN}(0, \sigma_n^2 \mathbf{I}_n)$, each real and
  imaginary coordinate in $\mathbb{R}^{2n}$ has variance $\sigma_n^2 / 2$
  (`Papers.arxiv_2110_08049.covMatrix_complexAWGNLaw`), whereas the real-valued channel kernel
  covariance matrix on $\mathbb{R}^{2n}$ is $\sigma_n^2 \mathbf{I}_{2n}$
  (`Papers.arxiv_2110_08049.covMatrix_wirelessChannelKernel`).
- **4-gram BLEU sequence length (`Section IV`, `main.tex:315, 345-350`)**: $4$-gram BLEU
  (`Papers.arxiv_2110_08049.bleuFourScore`) requires sentences of length at least $4$ so that
  $4$-gram multisets are nonempty (`Papers.arxiv_2110_08049.bleuScore_self`).
- **Cross-vocabulary translation reference (`Section IV`, `main.tex:366-368`)**: When source and
  receiver alphabets differ ($\mathcal{M}_t \ne \mathcal{M}_r$), Bayes $0$-$1$ error lower bounds
  compare decoder predictions against an explicit reference translation map
  `refTrans : Mt → Mr` (`Papers.arxiv_2110_08049.cross_vocab_bayes_error_lower_bound`).

## Source & Attribution

- **Title**: *Learning Semantics: An Opportunity for Effective 6G Communications*
- **Authors**: Mohamed Sana, Emilio Calvanese Strinati (CEA-Leti, Université Grenoble Alpes,
  F-38000 Grenoble, France)
- **Source**: <https://arxiv.org/abs/2110.08049> (exact formalized version: `arXiv:2110.08049v1`,
  submitted 2021-10-14; staged LaTeX source `main.tex`)
- **Copyright**: Copyright © 2021 Mohamed Sana, Emilio Calvanese Strinati (retained under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided
  without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license
  (<https://creativecommons.org/licenses/by/4.0/legalcode#s5>).
- **Modifications & Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2110_08049.lean` and
  `Papers/arxiv_2110_08049/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from `arXiv:2110.08049v1`, translating the mathematical
  definitions, statements, and proofs into Lean 4 and providing repaired statements and Lean
  counterexamples for three statement discrepancies documented in
  [Formalization Notes](#formalization-notes).
- **Non-Endorsement**: No endorsement by or affiliation with the original authors, CEA-Leti,
  Université Grenoble Alpes, or copyright holders is implied.

## Scope

- **Formalized scope**: Covers all formal mathematical content in the compiled LaTeX source
  (`main.tex` up to `\end{document}`), including:
  - Semantic source/channel coding, encoder symbol distributions, semantic redundancy
    $H_\theta(X \mid M)$ and semantic ambiguity $H_\theta(M \mid X)$, encoder complexity
    $I_\theta(X; M)$, MAP semantic decoding and Bayes $0$-$1$ optimality, semantic equivalence
    quotients, channel mutual information, Data Processing inequalities, average transmission rate
    $R$, and accuracy–complexity trade-off $\tau$ (Sections II.A–II.C and III.B).
  - True encoder posterior $p_\theta(m \mid y)$, expected KL distortion
    $\mathrm{EKL}_{\theta, \vartheta}$, cross-entropy loss
    $\mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}}$, semantic representation learning loss
    $\mathcal{L}_{\theta, \vartheta}^{\alpha, \beta}$, repaired cross-entropy decompositions and
    surrogate upper bounds, and Lean counterexamples to three source statement discrepancies
    (Sections II.B and II.D).
  - Transformer-enabled end-to-end semantic communication architecture: multi-head self-attention
    semantic generator, $\mathbb{C}^n \simeq \mathbb{R}^{2n}$ channel symbol representation with
    constellation power normalization $\mathbb{E}[\|\mathbf{x}\|] = 1$, feed-forward channel
    encoder, circularly symmetric complex AWGN $\mathcal{CN}(0, \sigma_n^2 \mathbf{I})$ and
    fading Markov kernel, Zero-Forcing equalization and feed-forward channel decoder, Softmax MAP
    semantic interpreter, and auto-regressive causal prefix invariance (Section III.A, Figure 1,
    Remark 2).
  - Uniform-weight $K$-gram BLEU score ($K = 4$), character-length weighted adaptive symbol
    allocation (Eq. (15)) with strict dominance in $\tau$, cross-language semantic ambiguity and
    Bayes $0$-$1$ error lower bounds (Section IV), and concrete non-degenerate end-to-end system
    witnesses instantiating all components jointly.
- **Empirical experiments outside formal theorem scope**: Section IV (Figures 2–5) reports
  numerical neural-network training experiments on the Tatoeba English–French corpus (trained at
  7 dB SNR with batch size 256, MINE mutual information estimation, and Google Translate /
  64-QAM benchmarks). Those empirical training curves are simulation evaluations rather than
  formal theorems; their underlying mathematical metrics, adaptive symbol-allocation formulas,
  and cross-language collision bounds are formalized generally and verified on concrete finite
  and continuous witnesses in `SystemWitnesses.lean`.

## Module Overview & Section Mapping

| Paper Section / Equation | Content | Lean Module (`namespace Papers.arxiv_2110_08049`) |
|:--- |:--- |:--- |
| Section II.A, Eq. (1) (``) | Encoder symbol distribution $p_\theta(x)$ (discrete `PMF` & general `Measure`), semantic redundancy $H_\theta(X \mid M)$, semantic ambiguity $H_\theta(M \mid X)$ | [`SemanticChannel.lean`](Papers/arxiv_2110_08049/SemanticChannel.lean) |
| Section II.A, Eq. (2) (``), Lemma 1 & Eq. (3) | Encoder complexity $I_\theta(X; M)$ and equivalence with minimizing $H_\theta(X)$ under zero redundancy | [`SemanticChannel.lean`](Papers/arxiv_2110_08049/SemanticChannel.lean) |
| Section II.B, Eq. (4) & Section III.A, Eq. (12) | MAP semantic decoder $\hat{m} = \arg\max_{m' \in \mathcal{M}_r} q_\vartheta(m' \mid y)$ and Bayes $0$-$1$ error optimality | [`SemanticChannel.lean`](Papers/arxiv_2110_08049/SemanticChannel.lean) |
| Section II.B, Eqs. (5)–(6) (``, ``) | True posterior $p_\theta(m \mid y)$, expected KL distortion $\mathrm{EKL}_{\theta, \vartheta}$, and posterior-matching optimality | [`SemanticLoss.lean`](Papers/arxiv_2110_08049/SemanticLoss.lean) |
| Section II.C, Eq. (7) (``) | Semantic equivalence quotients, error probability gap, channel mutual information $I_\theta(X; Y)$, and Data Processing inequalities | [`SemanticChannel.lean`](Papers/arxiv_2110_08049/SemanticChannel.lean) |
| Section II.D, Eqs. (8)–(9) (``, ``) | Semantic representation loss $\mathcal{L}_{\theta, \vartheta}^{\alpha, \beta}$ and cross-entropy loss $\mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}}$ | [`SemanticLoss.lean`](Papers/arxiv_2110_08049/SemanticLoss.lean) |
| Section II.D, Lemma 2 (Eq. (10)), Lemma 3 (Eq. (11)), Remark 1 | Repaired cross-entropy decomposition, surrogate upper bound $\mathcal{L}_{\theta, \vartheta}^{\mathrm{CE}} - \alpha I_\theta(X; Y)$, equality conditions, and counterexamples | [`SemanticLoss.lean`](Papers/arxiv_2110_08049/SemanticLoss.lean) |
| Section III.A & Figure 1 (``) | Multi-head attention semantic generator, $\mathbb{C}^n \simeq \mathbb{R}^{2n}$ power normalization, FNN channel encoder/decoder, fading + complex AWGN kernel, Zero-Forcing equalizer, Softmax interpreter, and auto-regressive causal invariance (Remark 2) | [`TransformerArchitecture.lean`](Papers/arxiv_2110_08049/TransformerArchitecture.lean) |
| Section III.B, Eqs. (13)–(14) (``, ``) | Average transmission rate $R = I_\theta(X; Y) / T_s$ and accuracy–complexity trade-off $\tau = \mathbb{E}[n]^{-1}(1 - \psi_{\theta, \vartheta}(M, \hat{M}))$ | [`SemanticChannel.lean`](Papers/arxiv_2110_08049/SemanticChannel.lean) |
| Section IV (``), Eq. (15) & Figs. 2–5 | BLEU-$K$ ($K = 4$) score and distortion, character-weighted adaptive symbol allocation $n_i$, strict dominance in $\tau$, and cross-language ambiguity / Bayes error lower bounds | [`AdaptiveEncoding.lean`](Papers/arxiv_2110_08049/AdaptiveEncoding.lean) |
| Sections II–IV (End-to-End Integration) | Concrete multi-layer Transformer E2E pipeline, auto-regressive interpreter, adaptive symbol allocation, and cross-language mismatch rate-capacity witnesses | [`SystemWitnesses.lean`](Papers/arxiv_2110_08049/SystemWitnesses.lean) |
| Umbrella Export | Public re-export of all five formalization modules | [`../arxiv-2110.08049.lean`](Papers/arxiv_2110_08049/) |

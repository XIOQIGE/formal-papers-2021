# $\phi$-$\delta$-Primary Hyperideals in Krasner Hyperrings

## Formalization Notes

The following statement discrepancies were identified in the compiled LaTeX source (`main.tex`, `arXiv:2111.02501v2`) during formalization:

1. **Omitted containment $\phi(N) \subseteq N$ in Section 2 four-way characterization (`main.tex`, Theorem 2, lines 327–340, and Corollary 2, lines 373–376)**
   - **Note**: Section 2 allows an arbitrary function $\phi : L(\Re) \to L(\Re) \cup \{\emptyset\}$ without requiring $\phi(N) \subseteq N$, yet the proof of `(i) \Longrightarrow (ii)` (line 347) explicitly invokes $\phi(N) \subseteq N$ to deduce $N \cup (\phi(N) : a) \subseteq (N : a)$. Likewise, Corollary 2 (`main.tex`, lines 373–376) invokes Theorem 2 to deduce $T \circ \sqrt{\phi(T)} \subseteq \phi(T)$, which requires $\phi(T) = I \subseteq T$.
   - **Counterexample**: In the commutative unital Krasner hyperring $\Re = \mathrm{DiscreteHyper}(\mathbb{Z})$ with prime hyperideal $N = (2)$, constant map $\phi(I) = \Re$, and $a = 1 \notin N$, $N$ is vacuously $\phi$-prime, whereas $(N : 1) = (2) \neq \Re = N \cup (\phi(N) : 1)$, falsifying `(i) \Longrightarrow (ii)` and `(i) \Longrightarrow (iii)`.
   - **Lean formalization**: Counterexample proved in `Papers.arxiv_2111_02501.counterexample_thmchar_without_subset` (`Counterexamples.lean`); unconditional `(i) \Longleftrightarrow (iv)` proved in `isPhiPrime_iff_hyperideal_mul`, full four-way equivalence under `leReductionVal (ϕ N) (some N)` proved in `isPhiPrime_tfae`, and Corollary 2 under `I ≤ T` proved in `mul_radical_le_of_isPhiPrime_of_not_isPrime` (`PrimeHyperideals.lean`).

2. **Single-valuedness requirement for the Krasner hyperring isomorphism $\Re \cong X \times Y$ (`main.tex`, Section 2 Theorem 3(ii), lines 434–440, and Section 3 Theorem 6(ii), lines 774–780)**
   - **Note**: When $M$ is finitely generated and $\phi$-prime (or $\phi$-primary) with $\phi \le \phi_3$ and $M^2 \neq 0$, the additive decomposition $M = N \oplus M^2$ holds in every commutative Krasner hyperring, whereas identifying $\Re$ isomorphically with $X \times Y = \Re(1 - m) \times \Re m$ requires hyperaddition on $\Re$ to be single-valued (`∀ x y, (HyperAdd.hadd x y).Subsingleton`) so that $x \in e x + m x$ uniquely recovers $x$ from $(e x, m x)$.
   - **Counterexample**: In the five-element multivalued commutative Krasner quotient hyperring $\Re = (\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}) / \{\pm 1\}$, $m = [(0, 1)]$ and $e = [(1, 0)]$ are orthogonal idempotents with $1 \in e + m$, and $M = (m)$ is finitely generated $\phi_2$-prime and $\phi_2$-primary with $M^2 = M \neq \{0\}$, yet $\lvert \Re \rvert = 5 \neq 4 = \lvert \Re e \times \Re m \rvert$, so no Krasner hyperring isomorphism $\Re \xrightarrow{\sim} \Re e \times \Re m$ exists.
   - **Lean formalization**: Counterexample proved in `Papers.arxiv_2111_02501.counterexample_fg_decomp_multivalued_non_equiv` (`Counterexamples.lean`); repaired decomposition theorems proving $M = N \oplus M^2$ unconditionally and supplying `KrasnerEquiv R (KrasnerProd (span {e}) (span {m}))` under single-valued hyperaddition proved in `fg_isPhiPrime_decomp` (`PrimeHyperideals.lean`) and `fg_isPhiPrimary_decomp` (`PrimaryHyperideals.lean`).

3. **Omitted containment $\varphi_i(N_i) \subseteq N_i$ in Section 2 product classification (`main.tex`, Proposition 3, lines 474–490)**
   - **Note**: The classification of $(\varphi_1 \times \varphi_2)$-prime proper hyperideals in $\Re_1 \times \Re_2$ is stated for arbitrary functions $\varphi_i : L(\Re_i) \to L(\Re_i) \cup \{\emptyset\}$ without requiring $\varphi_i(N_i) \subseteq N_i$.
   - **Counterexample**: In $\mathrm{DiscreteHyper}(\mathbb{Z}) \times \mathrm{DiscreteHyper}(\mathbb{Z})$, taking $N_1 = (4)$, $N = N_1 \times N_1$, and $\varphi_1(I) = \varphi_2(I) = \Re$ makes $N$ vacuously $(\varphi_1 \times \varphi_2)$-prime while neither factor equals $\Re$ and $\varphi_i(N_i) \neq N_i$, falling outside all three listed classification cases.
   - **Lean formalization**: Counterexample proved in `Papers.arxiv_2111_02501.counterexample_prime_prod_without_subset` (`Counterexamples.lean`); repaired classification assuming `leReductionVal (φ₁ (Hyperideal.prodFst N)) (some (Hyperideal.prodFst N))` and `leReductionVal (φ₂ (Hyperideal.prodSnd N)) (some (Hyperideal.prodSnd N))` proved in `isPhiPrime_prod_iff` (`PrimeHyperideals.lean`).

4. **Omitted containment $\phi(N) \subseteq N$ in Section 3 four-way characterization (`main.tex`, Theorem 5, lines 676–689)**
   - **Note**: As in Section 2, Theorem 5 states the four-way equivalence for an arbitrary function $\phi : L(\Re) \to L(\Re) \cup \{\emptyset\}$ without requiring $\phi(N) \subseteq N$, while the proof of `(i) \Longrightarrow (ii)` (line 693) uses $N \cup (\phi(N) : a) \subseteq (N : a)$.
   - **Counterexample**: With $\Re = \mathrm{DiscreteHyper}(\mathbb{Z})$, $N = (2)$, $\phi(I) = \Re$, and $a = 1 \notin \sqrt{N}$, $N$ is $\phi$-primary while $(N : 1) = (2) \neq \Re = N \cup (\phi(N) : 1)$.
   - **Lean formalization**: Counterexample proved in `Papers.arxiv_2111_02501.counterexample_thmchar2_without_subset` (`Counterexamples.lean`); unconditional `(i) \Longleftrightarrow (iv)` proved in `isPhiPrimary_iff_hyperideal_mul` and full four-way equivalence under `leReductionVal (ϕ N) (some N)` proved in `isPhiPrimary_tfae` (`PrimaryHyperideals.lean`).

5. **Omitted containment $\varphi_i(N_i) \subseteq N_i$ in Section 3 product classification (`main.tex`, Proposition 6, lines 824–841)**
   - **Note**: As in Section 2, the classification of $(\varphi_1 \times \varphi_2)$-primary proper hyperideals in $\Re_1 \times \Re_2$ omits $\varphi_i(N_i) \subseteq N_i$.
   - **Counterexample**: With $N_1 = (4)$, $N = N_1 \times N_1$, and $\varphi_1(I) = \varphi_2(I) = \Re$ in $\mathrm{DiscreteHyper}(\mathbb{Z}) \times \mathrm{DiscreteHyper}(\mathbb{Z})$, $N$ is $(\varphi_1 \times \varphi_2)$-primary yet falls outside all three listed classification cases.
   - **Lean formalization**: Counterexample proved in `Papers.arxiv_2111_02501.counterexample_primary_prod_without_subset` (`Counterexamples.lean`); repaired classification assuming $\varphi_i(N_i) \subseteq N_i$ proved in `isPhiPrimary_prod_iff` (`PrimaryHyperideals.lean`).

6. **Omitted properness guard $a \notin T$ in Section 4 element-colon stability (`main.tex`, Theorem 8(i), lines 1157–1159)**
   - **Note**: Section 4 Theorem 8(i) states that if $T$ is a $\phi$-$\delta$-primary hyperideal of $\Re$ satisfying $(\phi(T) : a) = \phi(T : a)$ for each $a \in \Re$, then $(T : a)$ is a $\phi$-$\delta$-primary hyperideal of $\Re$. Under the paper's definition (lines 961–964), $\phi$-$\delta$-primary hyperideals must be proper ($N \in L^*(\Re)$), whereas $(T : a) = \Re$ whenever $a \in T$.
   - **Counterexample**: In $\Re = \mathrm{DiscreteHyper}(\mathbb{Z})$, taking $T = (2)$, $\phi = \phi_\emptyset$, $\delta = \delta_0$, and $a = 0 \in T$ satisfies all hypotheses of part (i), yet $(T : 0) = \Re$ is improper and therefore not $\phi$-$\delta$-primary.
   - **Lean formalization**: Counterexample proved in `Papers.arxiv_2111_02501.counterexample_colonElem_improper_when_mem` (`Counterexamples.lean`); amended theorem with explicit hypothesis `a ∉ T` proved in `isPhiDeltaPrimary_colonElem` (`PhiDeltaPrimary.lean`).

7. **Omitted absorption hypothesis $b \cdot m \in T$ in Section 4 $\delta$-primality criterion (`main.tex`, Theorem 9, lines 1196–1200)**
   - **Note**: Section 4 Theorem 9 states that if $T$ is a $\phi$-$\delta$-primary hyperideal with $\delta(T) \circ T \nsubseteq \phi(T)$, then $T$ is $\delta$-primary. In the proof (lines 1213–1214), the inclusion $(a \oplus b) \circ (m \oplus m') \subseteq T - \phi(T)$ for $b \in \delta(T)$ and $m \in \Re$ requires $b \cdot m \in T$ (and $b \cdot m \in \phi(T)$ when $a \cdot m \in \phi(T)$), which fails when $\delta(T) \cdot \Re \nsubseteq T$.
   - **Counterexample**: In $\Re = \mathrm{DiscreteHyper}(\mathbb{Z}[X, Y]/(3 X, X^2, X Y))$, taking $T = (Y^2)$, $\phi(I) = (3 Y^2, Y^3)$ if $Y^2 \in I$ and $\{0\}$ otherwise, and $\delta(N) = N \sqcup (2, X, Y)$, $T$ is $\phi$-$\delta$-primary and $2 \cdot Y^2 = 2 Y^2 \in (\delta(T) \cdot T) \setminus \phi(T)$, yet $X \cdot 3 = 0 \in T$ with $X \notin T$ and $3 \notin \delta(T)$, so $T$ is not $\delta$-primary.
   - **Lean formalization**: Counterexample proved in `Papers.arxiv_2111_02501.counterexample_deltaPrimary_of_not_mul_le` (`Counterexamples.lean`); amended theorem proved in `isDeltaPrimary_of_isPhiDeltaPrimary_of_not_mul_le` (`PhiDeltaPrimary.lean`).

8. **Omitted kernel and quotient well-formedness hypotheses in Section 4 (`main.tex`, globality remark lines 1230–1231, Theorem 11 lines 1296–1300, and Theorem 12 lines 1399–1412)**
   - **Note**:
     1. At line 1230, $\phi_0(N) = \{0\}$ is stated to be global for all good homomorphisms $\mu : \Re \to \hat{S}$; in fact $\phi_0(\mu^{-1}(M)) = \{0\}$ while $\mu^{-1}(\phi_0(M)) = \ker(\mu)$, so equality holds if and only if $\ker(\mu) = \{0\}$.
     2. In Theorem 11 (lines 1296–1300), forming the quotient $\Re / \phi(N)$ requires $\phi(N) = I \in L(\Re)$ ($\phi(N) \neq \emptyset$) and quotient compatibility $\delta(N / I) = \delta(N) / I$.
     3. In Theorem 12 (lines 1399–1412), deducing $N_i = \Re_i$ from $1 \in \gamma_i(N_i)$ (line 1428) requires that $\gamma_i$ preserves properness ($J \neq \Re_i \implies \gamma_i(J) \neq \Re_i$).
   - **Counterexamples**:
     1. Applying the canonical quotient projection $\mu : \mathrm{DiscreteHyper}(\mathbb{Z}) \to \mathrm{DiscreteHyper}(\mathbb{Z}) / \mathrm{DiscreteHyper}(\mathbb{Z})$ to $M = \top$ gives $\phi_0(\mu^{-1}(M)) = \{0\} \neq \mathrm{DiscreteHyper}(\mathbb{Z}) = \mu^{-1}(\phi_0(M))$.
     2. In $\mathrm{DiscreteHyper}(\mathbb{Z}) \times \mathrm{DiscreteHyper}(\mathbb{Z})$, taking $N = (2) \times (2)$, $\varphi_1 = \varphi_2 = \phi_0$, and $\gamma_1 = \gamma_2 = \mathrm{const}\ \top$ makes $N$ $(\varphi_1 \times \varphi_2)$-$(\gamma_1 \times \gamma_2)$-primary with $\varphi_i(N_i) \neq N_i$, yet neither factor equals $\top$.
   - **Lean formalization**: Counterexamples proved in `Papers.arxiv_2111_02501.not_isGlobalReduction_phiZero` (`PhiDeltaPrimary.lean`) and `Papers.arxiv_2111_02501.counterexample_phiDeltaPrimary_prod_without_proper_gamma` (`Counterexamples.lean`); amended theorems proved in `isGlobalReduction_phiZero`, `isPhiDeltaPrimary_iff_weakly_quotient`, and `isPhiDeltaPrimary_prod_iff` (`PhiDeltaPrimary.lean`).

## Source & Attribution

- **Title**: *$\phi$-$\delta$-Primary Hyperideals in Krasner Hyperrings*
- **Author(s)**: Elif Kaya, Melis Bolat, Serkan Onar, Bayram Ali Ersoy, Kostaq Hila
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2111.02501 (`arXiv:2111.02501v2`); arXiv math.GM (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of every formalizable definition, example, remark, proposition, theorem, and corollary in the compiled LaTeX source of `arXiv:2111.02501v2` (`main.tex`).

All statements are formulated on the canonical algebraic hyperstructure carriers in `PaperLib.Algebra.Hyperstructure` (`NonUnitalKrasnerHyperring`, `KrasnerHyperring`, `CommKrasnerHyperring`, `Hyperideal`, `KrasnerHom`, `KrasnerEquiv`, `KrasnerProd`, and `KrasnerLocalization`). Eight minor statement discrepancies in `arXiv:2111.02501v2` are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Structure

- [`Papers/arxiv_2111_02501.lean`](Papers/arxiv_2111_02501/): Root export module re-exporting all submodules below.
- [`Defs.lean`](Papers/arxiv_2111_02501/Defs.lean): Hyperideal reductions (`Option (Hyperideal R)`), hyperideal expansions, finite-intersection closure of expansions, standard families ($\phi_\emptyset, \phi_0, \phi_w, \phi_n, \phi_2, \phi_1$ and $\delta_0, \delta_1, \delta_{\mathrm{res}}, \delta_{\mathrm{ann}}, \delta_M$), the reduction chain inequalities, predicates `IsPhiPrime`, `IsPhiPrimary`, `IsDeltaPrimary`, `IsPhiDeltaPrimary`, weakly / almost / $n$-almost / $w$-specializations, and the seven classification equivalences (Sections 1–4).
- [`PrimeHyperideals.lean`](Papers/arxiv_2111_02501/PrimeHyperideals.lean): Section 2 theory of $\phi$-prime hyperideals — reduction monotonicity, $w$-prime and $n$-almost prime hierarchy, square-inclusion primality criterion ($T^2 \subseteq \phi(T)$ when not prime) and $\phi \le \phi_3$ collapse, four-way characterization via element colons and hyperideal products, radical absorption, quotient and localization stability, product hyperideal transfer, finitely generated idempotent decomposition, and product classification.
- [`PrimaryHyperideals.lean`](Papers/arxiv_2111_02501/PrimaryHyperideals.lean): Section 3 theory of $\phi$-primary hyperideals — reduction monotonicity, $w$-primary and $n$-almost primary hierarchy, square-inclusion primary criterion and $\phi \le \phi_3$ collapse, four-way characterization via element colons outside $\sqrt{N}$ and hyperideal products, quotient and localization stability, product transfer, finitely generated idempotent decomposition, and product classification.
- [`PhiDeltaPrimary.lean`](Papers/arxiv_2111_02501/PhiDeltaPrimary.lean): Section 4 theory of $\phi$-$\delta$-primary hyperideals — reduction and expansion monotonicity, $w$-$\delta$-primary hierarchy, directed union stability, five-way TFAE characterization via element colons, hyperideal products, and hyperideal colons, element-colon stability, radical equality $\delta(T) = \sqrt{T}$, $\delta$-primality criterion when $\delta(T) \cdot T \nsubseteq \phi(T)$, global expansions and reductions, morphism preimage and epimorphism invariance, subhyperideal and quotient corollaries, reduction to weakly $\delta$-primary hyperideals modulo $\phi(N)$, localization stability, and Cartesian product constructions and classification.
- [`Counterexamples.lean`](Papers/arxiv_2111_02501/Counterexamples.lean): Compiling Lean counterexamples for the omitted hypotheses noted in `## Formalization Notes`, together with concrete non-vacuity witnesses on the genuinely multivalued commutative Krasner hyperring `NatSignHyper` and its Cartesian square.
- `## Formalization Notes`: Detailed notes, compiling counterexamples, and amended statements for statement discrepancies in `arXiv:2111.02501v2`.

# Nonlinear $*$-Jordan-Type Derivations on Alternative $*$-Algebras (`arXiv:2105.00955v1`)

## Formalization Notes

Source: Aline Jaqueline de Oliveira Andrade, Gabriela C. Moraes, Ruth Nascimento Ferreira, Bruno Leonardo Macedo Ferreira, *Nonlinear $*$-Jordan-type derivations on alternative $*$-algebras*, `arXiv:2105.00955v1` (`main.tex`).

### 1. Omitted nontrivial-projection ($\dim_{\mathbb{C}} A > 1$) hypothesis in Theorem 22 and Corollary 23 (`main.tex`, Section 3, lines 834–848)

- **Statement in source**: Theorem 22 (`main.tex`, Section 3, lines 834–840) states that if $A$ is an alternative $W^*$-factor and $\Phi : A \to A$ satisfies the two-sided unit specialization of equation `(1)` for some $n \ge 2$, then $\Phi$ is an additive $*$-derivation; Corollary 23 (`main.tex`, Section 3, lines 843–848) states the equivalence between nonlinear $*$-Jordan-type derivations and additive $*$-derivations on an arbitrary alternative $W^*$-factor $A$.
- **Mathematical issue**: An alternative $W^*$-factor $A$ contains a nontrivial symmetric idempotent $e \ne 0, 1_A$ (a nontrivial projection, required to apply Corollary 3) if and only if $\dim_{\mathbb{C}} A > 1$. For the 1-dimensional alternative $W^*$-factor $A = \mathbb{C}$, every idempotent satisfies $e \in \{0, 1\}$ (`not_exists_nontrivial_projection_complex`), and the Jordan $*$-product reduces to $a \bullet b = 2\,\mathrm{Re}(a)\,b$. Consequently, the $\mathbb{R}$-linear map $\Phi : \mathbb{C} \to \mathbb{C}$ defined by $\Phi(z) = i\,\mathrm{Re}(z)$ satisfies $\mathrm{Re}(\Phi(z)) = 0$ and $\Phi(r z) = r \Phi(z)$ for all $r \in \mathbb{R}$, hence is a nonlinear $*$-Jordan $n$-derivation for every $n \ge 2$ (and in particular satisfies the two-sided unit specialization for all $n \ge 2$), yet is neither multiplicative ($\Phi(i \cdot i) = -i \ne 0 = \Phi(i) i + i \Phi(i)$) nor $*$-preserving ($\Phi(\bar{1}) = \Phi(1) = i \ne -i = \overline{\Phi(1)}$).
- **Formalization**:
  - Counterexample: `Papers.arxiv_2105_00955.section3_theorem_false_without_nontrivial_projection` (together with `isAlternativeWStarFactor_complex`, `complexCounterexampleMap_isNonlinearStarJordanNDerivation`, and `not_isAdditiveStarDerivation_complexCounterexampleMap`) in `Papers/arxiv_2105_00955/Application.lean`.
  - Adjusted formulation: `Papers.arxiv_2105_00955.section3_theorem_repaired` and `Papers.arxiv_2105_00955.section3_corollary_repaired` in `Papers/arxiv_2105_00955/Application.lean`, adding the hypothesis `∃ p : A, IsProjection p ∧ p ≠ 1` ($\dim_{\mathbb{C}} A > 1$).

### 2. Left-versus-right multiplication in the $A_{ij} A_{jj}$ case of Claim 20 (`main.tex`, Section 2, lines 780–793)

- **Statement in source**: In the proof of Claim 20 (`main.tex`, Section 2, lines 780–793), to show that $t_{ij} := \phi(a_{ij} b_{jj}) - \phi(a_{ij}) b_{jj} - a_{ij} \phi(b_{jj}) \in A_{ij}$ vanishes, the proof multiplies $a_{ij} b_{jj}$ on the left by $c_{ji} \in A_{ji}$ to deduce $c_{ji} t_{ij} = 0$ for all $c_{ji} \in A_{ji}$, and then invokes $(\spadesuit)$ ($x A \cdot e = 0 \implies x = 0$) and $(\clubsuit)$ ($x A \cdot (1_A - e) = 0 \implies x = 0$).
- **Mathematical issue**: Conditions $(\spadesuit)$ and $(\clubsuit)$ are right-annihilator conditions on $x A \cdot e_k$, whereas $c_{ji} t_{ij} = 0$ constrains left multiplication on $t_{ij}$ rather than right multiplication $t_{ij} A$.
- **Repair in formalization**: Using Claim 18(4) ($\phi(x^*) = \phi(x)^*$), we write $a_{ij} b_{jj} = (b_{jj}^* a_{ij}^*)^*$ with $b_{jj}^* \in A_{jj}$ and $a_{ij}^* \in A_{ji}$, reducing the $A_{ij} A_{jj}$ case directly to the already established $A_{jj} A_{ji}$ case without needing left-annihilator hypotheses (`aux_mul_offDiag_diag` in `Papers/arxiv_2105_00955/MainTheorem.lean`).

## Source & Attribution

- **Title**: *Nonlinear $*$-Jordan-type derivations on alternative $*$-algebras*
- **Author(s)**: Aline Jaqueline de Oliveira Andrade, Gabriela C. Moraes, Ruth Nascimento Ferreira, Bruno Leonardo Macedo Ferreira
- **Copyright**: Copyright © 2021 Aline Jaqueline de Oliveira Andrade, Gabriela C. Moraes, Ruth Nascimento Ferreira, Bruno Leonardo Macedo Ferreira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.00955v1 (`arXiv:2105.00955v1`); DOI: https://doi.org/10.33048/semi.2022.19.012; *Siberian Electronic Mathematical Reports* 19, 1 (2022), 125–137
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization verifies the results and proofs of Andrade–Moraes–Ferreira–Ferreira (`arXiv:2105.00955v1`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Jordan $*$-product and $n$-ary derivations**: Defines $a \bullet b = ab + ba^*$, the left-nested $n$-ary Jordan $*$-product $x_1 \bullet \cdots \bullet x_n$, the reduced monomial $\xi_a(x, y)$, nonlinear $*$-Jordan derivations, nonlinear $*$-Jordan triple derivations, nonlinear $*$-Jordan $n$-derivations, nonlinear $*$-Jordan-type derivations, and the two-sided unit specialization ($a_1 = \cdots = a_{n-2} = 1_A$).
- **Main Theorem and Corollaries (Sections 1–2)**: Proves Claims 5–21 (Section 2) in full generality for all $n \ge 2$ on any unital complex alternative $*$-algebra $A$ possessing a nontrivial symmetric idempotent $e$ satisfying $(\spadesuit)$ ($x A \cdot e = 0 \implies x = 0$) and $(\clubsuit)$ ($x A \cdot (1_A - e) = 0 \implies x = 0$). Concludes that every map satisfying the two-sided unit specialization of the nonlinear $*$-Jordan $n$-derivation identity is an additive $*$-derivation (Theorem 1, Section 1; `main_theorem`), establishes the equivalence between nonlinear $*$-Jordan-type derivations and additive $*$-derivations (Corollary 2, Section 1; `corollary1_iff`), and deduces the prime alternative $*$-algebra case (Corollary 3, Section 1; `corollary2_prime`).
- **Section 3 Application to Alternative $W^*$-Factors**: Formalizes alternative $C^*$-algebras, projections, alternative $W^*$-algebras, and alternative $W^*$-factors. Exhibits an explicit counterexample on the 1-dimensional alternative $W^*$-factor $A = \mathbb{C}$ (`section3_theorem_false_without_nontrivial_projection`) showing that the literal Theorem 22 requires the nontriviality hypothesis $\dim_{\mathbb{C}} A > 1$ (existence of a nontrivial projection $p \ne 0, 1_A$), and proves the repaired Theorem 22 and Corollary 23 (`section3_theorem_repaired`, `section3_corollary_repaired`). See `## Formalization Notes` for details.
- **Concrete Non-Associative Witness**: Equips Zorn's split complex octonion algebra `TauCeti.Octonion ℂ` with the conjugate-transpose involution, proving it is a prime non-associative alternative $*$-algebra with a nontrivial symmetric idempotent satisfying $(\spadesuit)$ and $(\clubsuit)$ and exhibiting a nonzero additive $*$-inner derivation (`octonion_joint_witness`).

## Module Map

- `PaperLib/Algebra/NonAssociative/AlternativePeirce.lean`: Reusable Peirce decomposition of unital alternative rings (`altIdemp`, `altPeirceProj`, `altPeirceAddSubgroup`, direct-sum decomposition, Peirce multiplication rules (i)–(iv)) and Schafer's inner derivations `altInnerDeriv`.
- `Papers/arxiv_2105_00955/Basic.lean`: Jordan $*$-product, $n$-ary left-nested Jordan $*$-products, $\xi_a(x, y)$, derivation and ring predicates, and Peirce annihilator criteria.
- `Papers/arxiv_2105_00955/Additivity.lean`: Claims 5–12 (`claim1_map_zero` through `claim8_additive`), proving additivity of $\Phi$ for all $n \ge 2$.
- `Papers/arxiv_2105_00955/StarJordan.lean`: Claims 13–17 (`claim9_map_one_jordanStarProd` through `claim13_map_star`), proving $\Phi(1_A) = 0$, $\Phi(a \bullet b) = \Phi(a) \bullet b + a \bullet \Phi(b)$, and $\Phi(a^*) = \Phi(a)^*$.
- `Papers/arxiv_2105_00955/MainTheorem.lean`: Auxiliary inner-derivation reduction `auxInnerSubDeriv`, Claims 18–21 (`claim14_auxInnerSubDeriv` through `claim17_additiveStarDerivation`), Theorem 1 (`main_theorem`), Corollary 2 (`corollary1_iff`), and Corollary 3 (`corollary2_prime`).
- `Papers/arxiv_2105_00955/Application.lean`: Section 3 definitions (`IsAlternativeCStarAlgebra`, `IsProjection`, `IsAlternativeWStarAlgebra`, `IsAlternativeWStarFactor`), the 1-dimensional counterexample on $\mathbb{C}$, and the repaired Theorem 22 and Corollary 23 (`section3_theorem_repaired`, `section3_corollary_repaired`).
- `Papers/arxiv_2105_00955/Witness.lean`: Non-vacuity and separation witnesses on `TauCeti.Octonion ℂ`.

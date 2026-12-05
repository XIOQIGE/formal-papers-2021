module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marc Deshouillers, Mehdi Hassani,
   Mohammad Nasiri-Zare, "On a question of Luca and Schinzel over Segal-Piatetski-Shapiro
   sequences", arXiv:2104.11701, https://arxiv.org/abs/2104.11701, DOI:
   https://doi.org/10.1007/s11139-022-00684-z. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11701.TaylorFloor
public import Papers.arxiv_2104_11701.TrigSum
public import Papers.arxiv_2104_11701.PolynomialDensity
public import Papers.arxiv_2104_11701.LinearApprox
public import Papers.arxiv_2104_11701.MainTheorem

/-!
# Formalization of `arXiv:2104.11701`

Formalization in Lean 4 under standard Lean axioms of:
> Jean-Marc Deshouillers, Mehdi Hassani, and Mohammad Nasiri-Zare,
> *On a question of Luca and Schinzel over Segal-Piatetski-Shapiro sequences*,
> `arXiv:2104.11701`, The Ramanujan Journal (2022), DOI `10.1007/s11139-022-00684-z`.

## Modules

- `Papers.arxiv_2104_11701.TaylorFloor`: generalized binomial coefficients and truncated Taylor
  expansion of $(m + h)^c$ (Equation (2)), large-prime Mertens tail lower bound
  (Lemma 4), elementary integral/fractional part identities (Equations (9)–(11) and Lemma 5), and
  modulo-$1$ density criteria.
- `Papers.arxiv_2104_11701.TrigSum`: normalized multidimensional box discrepancy
  (Equation (3)), Erdős–Turán–Koksma–Szüsz inequality (Lemma 1), dyadic
  higher-derivative van der Corput bound (Lemma 3), and uniform fractional-power
  trigonometric sum bound (Lemma 2).
- `Papers.arxiv_2104_11701.PolynomialDensity`: modulo-$1$ density of
  $\bigl(\sum_{m \le n} \varphi(G(m)) / G(m)\bigr)_{n \ge 1}$ for nonconstant positive integral
  polynomials $G \in \mathbb{Z}[X]$ (Theorem 1).
- `Papers.arxiv_2104_11701.LinearApprox`: fractional-part congruence criterion
  (Lemma 6), normalized box discrepancy decay (Lemma 7), and local linear
  approximation $\lfloor (m + h)^c \rfloor \equiv r + h \pmod{R}$ for $1 \le h \le H$ with
  $m \le R^{\beta(c)}$ (Theorem 3, Equation (1)).
- `Papers.arxiv_2104_11701.MainTheorem`: fundamental totient-ratio block inequality
  (Equations (13) and (14)) and modulo-$1$ density of
  $\bigl(\sum_{m \le n} \varphi(\lfloor m^c \rfloor) / \lfloor m^c \rfloor\bigr)_{n \ge 1}$ for
  every real $c > 1$ (Theorem 2).
-/

@[expose] public section

namespace Papers.arxiv_2104_11701

end Papers.arxiv_2104_11701

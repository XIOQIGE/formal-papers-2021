# Collecting Coupons is Faster with Friends (`arXiv:2112.05830v1`)

- **Authors**: Dan Alistarh, Peter Davies
- **Source**: `arXiv:2112.05830v1` (`cs.DC`, `math.PR`), [https://arxiv.org/abs/2112.05830](https://arxiv.org/abs/2112.05830)
- **Scope**: Formalization of all definitions, lemmas, theorems, and corollaries in Sections 1–4 of the paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the open conjecture at the end of Section 4 stated as an explicit `Prop` definition.

## Mathematical Overview

In the distributed coupon collector problem, $m$ collectors sample coupons independently and uniformly at random from a universe of $n$ coupon types over $r_c$ synchronous collection rounds, and then interact in $r_e$ pairwise exchange rounds where in each round a uniformly random ordered pair of distinct collectors meets and transfers coupons according to a deterministic protocol.

The paper establishes tight trade-offs between collection rounds $r_c$ and pairwise exchange rounds $r_e$ for all $m$ collectors to obtain a full set of $n$ coupons:

1. **Classical single-collector baseline (`st:ub`, `st:lb`)**: For a single collector ($m = 1$), $r_c = n \ln n + \omega(n)$ samples suffice with probability $1 - o(1)$, while $r_c = n \ln n - \omega(n)$ samples succeed with probability $o(1)$.
2. **Extreme exchange regimes (Sections 2 & 3)**:
   - With zero exchanges ($r_e = 0$, Section 2), $r_c = O(n \log(mn))$ collection rounds (specifically $r_c \ge 2 n \ln(mn)$) suffice to succeed with probability at least $1 - \frac{1}{mn}$, while for $n \ge 2$, $r_c = \Omega(n \log(mn))$ rounds are necessary to succeed with any positive constant probability $\varepsilon > 0$.
   - With unlimited exchanges ($r_e = \infty$, Section 3), $r_c = O(n + \frac{n \log n}{m})$ collection rounds (specifically $r_c \ge 16(n + \frac{n \ln n}{m})$) suffice to succeed with probability at least $1 - \frac{1}{n}$, while $r_c = \Omega(n + \frac{n \log n}{m})$ rounds are necessary to succeed with any positive constant probability $\varepsilon > 0$.
3. **Main upper bound (`thm:mainub`, Section 4)**: With $r_c \ge 36 (n + \frac{n \ln n}{m})$ collection rounds and $r_e \ge 6 m \ln(mn)$ exchange rounds ($m \ge 2$, and $r_e = 0$ for $m = 1$), a deterministic greedy exchange protocol completes all $m$ collections with probability at least $1 - \frac{1}{mn}$.
4. **Main lower bounds (`lem:mainlb1`, `lem:mainlb2`, `thm:mainlb`, Section 4)**:
   - If $r_c \le \frac{1}{4} n \ln n$, then $r_e = \Omega(m \log n)$ exchange rounds are necessary to succeed with probability at least $1 - \frac{1}{n}$.
   - If $r_c = n \ln n - \omega(n)$, then $r_e = \Omega(m \log m)$ exchange rounds are necessary to succeed with any positive constant probability $\varepsilon > 0$.
   - Combining both bounds, if $r_c \le \frac{1}{4} n \ln n$, then $r_e = \Omega(m \log(mn))$ exchange rounds are necessary to succeed with probability at least $1 - \frac{1}{n}$.
5. **Open conjecture (Section 4)**: Whether $r_e = \Omega(m \log(mn))$ remains necessary when $r_c = O(n + \frac{n \ln n}{m})$ and only a positive constant success probability is required (`OptimalCollectionExchangeLowerBoundConjecture`).

## Module Map

| Paper Reference | Formalization Module | Main Declarations |
|---|---|---|
| Shared coupon-collector foundations (`st:lb`) | `PaperLib/Probability/Combinatorics/CouponCollector.lean` | `ProbabilityTheory.couponSampleMeasure`, `ProbabilityTheory.tendsto_couponSampleMeasure_real_surjective`, `ProbabilityTheory.tendsto_couponSampleMeasure_real_not_surjective`, `ProbabilityTheory.exists_couponSampleMeasure_real_surjective_lt` |
| Section 1.1 & Section 3 (Model & Protocols) | `Papers/arxiv_2112_05830/Model.lean` | `CollectionOutcome`, `collectionMeasure`, `initialCount`, `HasFullCollection`, `AllFullCollections`, `DistinctCollectorPair`, `ValidPairExchange`, `ExchangeProtocol`, `execPrefix`, `protocolMeasure`, `runProtocol`, `completable_via_exchanges_iff` |
| Sections 1.2, 2 & 3 (`lem:Chernoff`, `st:lb`, no-exchange & unlimited-exchange bounds) | `Papers/arxiv_2112_05830/ExtremeRegimes.lean` | `chernoff_lower_tail_bernoulli`, `motwani_raghavan_coupon_limit`, `no_exchange_upper_bound`, `no_exchange_lower_bound`, `unlimited_exchange_upper_bound`, `unlimited_exchange_lower_bound` |
| Section 4 (`thm:mainub`) | `Papers/arxiv_2112_05830/MainUpperBound.lean` | `SuccessfulCollectionPhase`, `successful_collection_phase_prob`, `greedyStep`, `greedyExchangeProtocol`, `greedy_protocol_invariant`, `greedy_protocol_exchanging_phase_prob`, `main_upper_bound` |
| Section 4 (`lem:mainlb1`) | `Papers/arxiv_2112_05830/MainLowerBoundLogN.lean` | `exchangeMeasure_real_not_involved_single`, `main_lower_bound_log_n` |
| Section 4 (`lem:mainlb2`, `thm:mainlb`, Conjecture) | `Papers/arxiv_2112_05830/MainLowerBound.lean` | `main_lower_bound_log_m`, `main_lower_bound`, `OptimalCollectionExchangeLowerBoundConjecture` |
| Root Entry | `Papers/arxiv_2112_05830.lean` | Re-exports all modules in `namespace Papers.arxiv_2112_05830` |

## Source & Attribution

- **Original Work**: Dan Alistarh, Peter Davies, *"Collecting Coupons is Faster with Friends"*, `arXiv:2112.05830` (v1), [https://arxiv.org/abs/2112.05830](https://arxiv.org/abs/2112.05830), copyright © 2021 the author(s).
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications & Disclaimer**: This repository contains an AI-generated Lean 4 formalization translating and formalizing the mathematical definitions, theorem statements, and proofs of the source paper. It is provided without warranties of any kind, and no endorsement by the original authors is implied.

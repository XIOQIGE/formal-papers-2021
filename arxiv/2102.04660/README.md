# Trustless, Privacy-Preserving Blockchain Bridges (`arXiv:2102.04660`)

Lean 4 formalization of Drew Stone, *Trustless, privacy-preserving blockchain bridges* (`arXiv:2102.04660`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems.

## Source & Attribution

- **Title**: *Trustless, privacy-preserving blockchain bridges*
- **Author(s)**: Drew Stone
- **Copyright**: Copyright © 2021 Drew Stone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.04660 (`arXiv:2102.04660`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper proposes a non-custodial, privacy-preserving cross-chain bridge smart contract `S` deployed symmetrically as `S_A` and `S_B` across two blockchains `A` and `B` equipped with mutual bounded-delay light clients. Users deposit fixed denominations into a local binary Merkle tree over a prime finite field `𝔽_p` and withdraw on either chain using a dual-root OR zkSNARK proof (`ℛ_{MR_A} ∪ ℛ_{MR_B}`) while exposing a public nullifier `sn = H(r)` relayed across chains within delay `D`. To prevent double-withdrawal race conditions across chains, withdrawals undergo a processing delay `D + ε` (`ε = O(1)`) combined with duplicate-nullifier detection upon relay updates.

All definitions, propositions, and protocol analyses from the compiled source `main.tex` are formalized under `namespace Papers.arxiv_2102_04660`, reusing canonical cryptographic and circuit-complexity infrastructure from `Cslib`, `CslibFrontier`, and `Mathlib`.

## Module Structure

- `Papers/arxiv_2102_04660.lean`: root re-export module.
- `Papers/arxiv_2102_04660/Primitives.lean` (§§2.1–2.2, `main.tex:101-135`):
  - Definition 1 (`main.tex:109-111`): prime-field collision-resistant hash families (`FieldHashCollisionResistant`, `fieldHashCollisionResistant_iff_negligible`) directly reusing `Cslib.Crypto.CollisionResistantFor` and `Cslib.Crypto.Negligible`.
  - Definition 2 (`main.tex:126-134`): arithmetic circuits over `ZMod p` via `Cslib.Circuits.Circuit (Cslib.Circuits.arithSignature (ZMod p))`, arithmetic-circuit satisfiability (`circuitSatisfies`), the `(Setup, Prove, Verify)` zkSNARK protocol structure (`SnarkProtocol`, `ArithSnarkProtocol`), formal definitions of completeness, soundness, zero-knowledge, succinctness, witness-extractability, and simulation-extractability (`IsZkSnark`, `SnarkSimulationExtractability`), and general pullback reduction theorems (`isZkSnark_pullback`, `snarkSimulationExtractability_pullback`).
- `Papers/arxiv_2102_04660/MerkleSnark.lean` (§2.3, `main.tex:136-165`):
  - Fixed-height binary Merkle trees over `ZMod p` (`FieldMerkleTree`, `MerklePath`, `recomputeRoot`, `verifyMerklePath`), path completeness (`verifyMerklePath_pathOf`), constructive hash-collision extraction (`eq_leaf_or_exists_compress_collision`, `mem_leaves_or_exists_compress_collision`), and direct bridges to `Cslib.Crypto.merkleVerify_merklePath` and `Cslib.Crypto.merklePositionBinding_of_hashFamily`.
  - Single-root (`merkleRelation`) and dual-root OR (`dualMerkleRelation`) relations (`main.tex:146-158`).
  - Explicit arithmetic-circuit constructions `singleMerkleCircuit` and `dualMerkleCircuit` with exact linear-in-`h` gate counts (`size_singleMerkleCircuit`, `size_dualMerkleCircuit`), polynomial-size preservation (`polynomiallyBounded_singleMerkleCircuit_size`, `polynomiallyBounded_dualMerkleCircuit_size`), and exact satisfaction equivalences over `ZMod p` (`singleMerkleCircuit_satisfied_iff`, `dualMerkleCircuit_satisfied_iff`).
  - Definition 3 (`main.tex:140-156`) and **Proposition 1 (`main.tex:159-164`)**: `proposition_1_merkle_snark_preserves_properties`, `proposition_1_dual_merkle_snark_preserves_properties`, `proposition_1_merkle_snark_simulation_extractable`, and `proposition_1_dual_merkle_snark_simulation_extractable`.
- `Papers/arxiv_2102_04660/BridgeContract.lean` (§§3–4.1, `main.tex:171-242`):
  - Definitions 4–7 (`main.tex:215-226`) and smart-contract interface (`BridgeContractState`, `.setup`, `.addHeader`, `.addBridgeState`, `.deposit`, `.withdraw`).
  - **Proposition 2 (`main.tex:237-242`)**: cross-chain transfer liveness (`proposition_2_cross_chain_transfer`) and end-to-end probabilistic light-client + zkSNARK union-bound liveness (`proposition_2_with_probabilistic_light_client`).
- `Papers/arxiv_2102_04660/DoubleWithdrawal.lean` (§4.2, `main.tex:243-265`):
  - Multi-chain delayed-withdrawal and duplicate-nullifier cancellation model (`BridgeExecution`, `.isCancelled`, `.isFinalized`, Modifications #1 and #2).
  - **Proposition 3 (`main.tex:250-259`)**: same-nullifier no-double-withdrawal across arbitrary chains and the two-chain bridge (`proposition_3_no_double_withdrawal_same_nullifier`, `proposition_3_two_chain_no_double_withdrawal`), plus the full different-nullifier conservation/collision reduction (`proposition_3_conservation_or_collision`).
  - **Proposition 4 (`main.tex:260-265`)**: sufficiency of processing delay `D + ε` for `ε = O(1)` (`proposition_4_delay_sufficient`) and exact sharpness showing any delay `< D + c_check` permits a simultaneous double withdrawal (`proposition_4_delay_sharpness`).
  - Exact staggered-submission cancellation characterization (`staggered_submission_cancellation_iff`), counterexample to the intermediate prose remark (`earlier_withdrawal_not_cancelled_counterexample`), and exact threshold for cancelling both submissions (`both_cancelled_iff_delay_ge_two_mul_D`).
- `Papers/arxiv_2102_04660/Extensions.lean` (§§4.3–5.1, `main.tex:266-285`):
  - §4.3 Storage Complexity (`storage_complexity_isTheta_light_client`).
  - §4.4 Free Mixer (`free_mixer_same_chain_withdrawal`, `free_mixer_anonymity_set_ge_max`, `free_mixer_anonymity_set_strict_growth`, `free_mixer_anonymity_set_disjoint_card`).
  - §5.1 Naive Reward Locking Duration (`naive_reward_lock_duration`).
  - Unconditional non-degenerate joint-hypothesis witness over `ZMod 17` with tree height `h = 2` (`nonvacuity_propositions_1_to_4`).

## Main Results Mapping

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2102_04660.*`) |
| :--- | :--- |
| Definition 1 (`main.tex:109-111`) | `FieldHashCollisionResistant`, `fieldHashCollisionResistant_iff_negligible` |
| Definition 2 (`main.tex:126-134`) | `SnarkProtocol`, `ArithSnarkProtocol`, `IsZkSnark`, `SnarkSimulationExtractability` |
| Definition 3 (`main.tex:140-156`) | `FieldMerkleTree`, `merkleRelation`, `dualMerkleRelation`, `merkleSnarkProtocol`, `dualMerkleSnarkProtocol` |
| Proposition 1 (`main.tex:159-164`) | `proposition_1_merkle_snark_preserves_properties`, `proposition_1_dual_merkle_snark_preserves_properties`, `proposition_1_merkle_snark_simulation_extractable`, `proposition_1_dual_merkle_snark_simulation_extractable` |
| Definitions 4–7 (`main.tex:215-226`) | `BridgeContractState` (`nullifiers`, `aRoots`, `bRoots`, `remoteHeaders`) |
| Proposition 2 (`main.tex:237-242`) | `proposition_2_cross_chain_transfer`, `proposition_2_with_probabilistic_light_client` |
| Proposition 3 (`main.tex:250-259`) | `proposition_3_no_double_withdrawal_same_nullifier`, `proposition_3_two_chain_no_double_withdrawal`, `proposition_3_conservation_or_collision` |
| Proposition 4 (`main.tex:260-265`) | `proposition_4_delay_sufficient`, `proposition_4_delay_sharpness` |
| Storage Complexity §4.3 (`main.tex:266-269`) | `storage_complexity_isTheta_light_client` |
| Free Mixer §4.4 (`main.tex:270-274`) | `free_mixer_same_chain_withdrawal`, `free_mixer_anonymity_set_ge_max`, `free_mixer_anonymity_set_strict_growth` |
| Naive Locking Rewards §5.1 (`main.tex:278-281`) | `naive_reward_lock_duration` |

## Upstream Library Declarations Used

- `Cslib.Crypto.Negligible` (`Cslib.Crypto.Negligible`)
- `Cslib.PolynomiallyBounded` (`Cslib.Foundations.Data.Nat.PolynomialBound`, `CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure`)
- `Cslib.Circuits.Circuit`, `Cslib.Circuits.Circuit.comp`, `Cslib.Circuits.Circuit.append`, `Cslib.Circuits.arithSignature`, `Cslib.Circuits.arithInterpretation` (`Cslib.Computability.Circuit.Basic`, `Cslib.Computability.Circuit.Composition`, `CslibFrontier.Computability.Circuit.Arithmetic`)
- `Cslib.Crypto.CollisionResistantFor`, `Cslib.Crypto.CollisionResistantForOn`, `Cslib.Crypto.HashFamily` (`CslibFrontier.Crypto.Computational.CollisionResistant`)
- `Cslib.Crypto.Game`, `Cslib.Crypto.Game.succProbability`, `Cslib.Crypto.Game.failProbability`, `Cslib.Crypto.Game.advantage` (`CslibFrontier.Crypto.Game`, `CslibFrontier.Crypto.Game.Order`)
- `Cslib.Crypto.merkleVerify`, `Cslib.Crypto.merkleVerify_merklePath`, `Cslib.Crypto.MerklePositionBinding`, `Cslib.Crypto.merklePositionBinding_of_hashFamily` (`CslibFrontier.Crypto.Computational.MerkleTree.Binding`)
- `Asymptotics.IsBigO`, `Asymptotics.IsTheta`, `ZMod`, `PMF` (`Mathlib`)

## Formalization Notes

1. **Intermediate cancellation remark in the proofs of Propositions 3 and 4 (`main.tex:258, 264`, `arXiv:2102.04660`)**:
   Both Proposition 3 ("With the modifications above, a user `u` cannot double withdraw tokens") and Proposition 4 ("A processing delay of `D + ε` for `ε = O(1)` is sufficient to secure the system against double withdrawals") hold as stated and are proved in full (`Papers.arxiv_2102_04660.proposition_3_no_double_withdrawal_same_nullifier`, `Papers.arxiv_2102_04660.proposition_3_conservation_or_collision`, and `Papers.arxiv_2102_04660.proposition_4_delay_sufficient`). However, the prose proofs at `main.tex:258` ("Both deposits will be cancelled") and `main.tex:264` ("The earliest withdrawal transaction would be cancelled, followed by the later withdrawal being cancelled") state that *both* submissions (including the earlier one) are cancelled when `u` submits at time `t` on `A` and waits `t'` before submitting on `B`. Under processing delay `Δ = D + ε` and exact relay delay `D`, if `ε < t' < D` then the relay from `B` arrives on `A` at `t + t' + D > t + D + ε`, after the earlier withdrawal on `A` has already finalized, whereas the relay from `A` arrives on `B` at `t + D < t + t' + D + ε` and cancels the *later* withdrawal on `B`. Thus double withdrawal is still prevented (at most one withdrawal finalizes), while the earlier withdrawal is cancelled if and only if `t' + c_check ≤ ε`.
   - Exact characterization: `Papers.arxiv_2102_04660.staggered_submission_cancellation_iff`.
   - Compiling counterexample to the intermediate both-cancelled remark under all standing hypotheses (`D = 10`, `c_check = 1`, `ε = 1`, `Δ = 11`, `t = 0`, `t' = 5` over `ZMod 17`): `Papers.arxiv_2102_04660.earlier_withdrawal_not_cancelled_counterexample`.
   - Exact threshold for cancelling *both* submissions across all `t' < D`: `Papers.arxiv_2102_04660.both_cancelled_iff_delay_ge_two_mul_D` (`2 * D - 1 + c_check ≤ Δ`).
   - Standing-hypothesis non-vacuity witness: `Papers.arxiv_2102_04660.nonvacuity_propositions_1_to_4`.

2. **Notation clarification in Definition 7 (`main.tex:225`, `arXiv:2102.04660`)**:
   The fourth state-variable definition at `main.tex:225` prints `B_roots` where the contract state box (`main.tex:206`) and interface (`main.tex:230-232`) refer to `B_headers` ("an array of headers of `B` that have been verified by the light client functionality"). The formalization models this field as `BridgeContractState.remoteHeaders`.

# Franchised Quantum Money (`arXiv:2110.09733`)

Lean 4 (`v4.36.0`) formalization of Bhaskar Roberts and Mark Zhandry, *"Franchised Quantum Money"* (`arXiv:2110.09733`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across 30 modules in `namespace Papers.arxiv_2110_09733`.

## Source & Attribution

- **Title**: *Franchised Quantum Money*
- **Author(s)**: Bhaskar Roberts, Mark Zhandry
- **Copyright**: Copyright © 2021 Bhaskar Roberts, Mark Zhandry (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.09733 (`arXiv:2110.09733`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All external results cited in the paper—including Ambainis's quantum adversary method (`[Amb00, Thm. 2]`, `thm_adv_method`) and Aaronson–Christiano's hidden-subspace no-cloning and no-sabotage theorems (`[AC12, Thm. 25]` and `[AC12, Lemma 21]`, `ac12_theorem25*` and `ac12_lemma21_no_sabotage`)—are proved unconditionally from first principles on standard Lean axioms.

## Formalization Notes

1. **Refinement of the goodness predicate for Lemma `f` (`main.tex:770-776, 812-839`, `arXiv:2110.09733`)**:
   In Section 6, the definition of a *good* master secret key `msk` (`main.tex:770-776`, formalized verbatim as `Papers.arxiv_2110_09733.IsGoodLiteral`) requires only that for every honest user `id < N - C`,
   `dim(V_adv ⊔ V_id) ≥ dim(V_adv) + t / 4` and `dim(W_adv ⊔ W_id) ≥ dim(W_adv) + t / 4`,
   without constraining the isotropic intersection `dim(A ⊓ A⊥)`. Under `IsGoodLiteral` alone, Lemma `thm:f` (`main.tex:812-839`) admits a counterexample whenever `dim(A ⊓ A⊥)` is large: specifically, `Papers.arxiv_2110_09733.lemma_f_literal_counterexample` (`Stabilizer.lean`) proves unconditionally for all `C < N` and `2 * t + 1 ≤ m` (in particular under all standing parameter bounds `2 * C * t ≤ m`, `8 * t ≤ m`, `C < N`, `t ≥ 1`) that there exist an `IsGoodLiteral` key `msk` with `dim(A ⊓ A⊥) = m - 1`, an honest user `id < N - C`, and a vector `x ∉ A` (chosen in `A⊥ \ A` orthogonal to `A ⊓ A⊥`) such that `x ∈ (W'_id)⊥` for every `M ∈ ℳ(A)` and hence `Pr_{M ∈_R ℳ(A)}[x ∈ (W'_id)⊥] = 1`.

   We repair the goodness predicate cleanly in `Papers.arxiv_2110_09733.IsGood` by adjoining the bound `8 * dim(A ⊓ A⊥) ≤ t` (`dim(A ⊓ A⊥) ≤ ⌊t/8⌋`). With this condition:
   - `IsGood` still holds with overwhelming probability over `msk ← Setup(1^λ)` (`lemma_good_prob_bound` and `lemma_good_overwhelming` in `GoodKeys.lean`, using the isotropic-intersection tail bound `prob_isotropic_intersection_ge` in `IsotropicBound.lean`);
   - Lemma `thm:f` holds unconditionally with explicit bound `2 · 2^{-⌊t/8⌋}` (`lemma_f_V` and `lemma_f_W` in `LemmaF.lean`); and
   - Every downstream result (`lemma_query_bound`, `lemma_worst_case_adv`, `lemma_avg_case_adv`, `thm_dist_adv`, `thm_simple_security`, `thm_simple_security_sabotage`, `fullFQM_secure_counterfeiting`, `fullFQM_secure_sabotage`) goes through unconditionally.

2. **Concrete black-box security reductions for Theorem `thm:counterfeiting` (`main.tex:626-669`)**:
   In `FullFQMSecurity.lean`, `fullFQM_counterfeiting_reduction` and `fullFQM_sabotage_reduction` establish explicit non-asymptotic bounds linking the Full FQM adversary `A` to explicit black-box reduction adversaries `fullCounterfeitForger A` / `fullSabotageForger A` (EUF-CMA forgers against `Sig`) and `fullCollisionCPAAdv P Enc`, `fullCounterfeitCPAAdv A` / `fullSabotageCPAAdv A` (CPA distinguishers against `Enc`). The asymptotic theorems `fullFQM_secure_counterfeiting` and `fullFQM_secure_sabotage` assume `Negligible` success/advantage of those explicit reduction adversaries—which is strictly stronger than universal polynomial-time computational security while avoiding vacuous information-theoretic EUF-CMA quantification over unbounded forgers. All joint hypotheses are unconditionally inhabited on concrete non-degenerate schemes and adversaries in `Witnesses.lean` (`witness_fullFQM`).

## Module Structure

- **Subspaces, Stabilizer Action & Good Keys**: `Subspaces.lean`, `Stabilizer.lean`, `IsotropicBound.lean`, `LemmaF.lean`, `GoodKeys.lean`
- **Distinguishing Game & Ambainis Adversary Method**: `DistinguishingGame.lean`
- **Aaronson–Christiano `[AC12]` Hidden-Subspace No-Cloning & No-Sabotage**: `SubspaceCounting.lean`, `SchurNoCloning.lean`, `SuperspaceHybrid.lean`, `PhaseCircuit.lean`, `CoherentVerifier.lean`, `AaronsonChristiano.lean`
- **Abstract FQM & Simple Construction (Sections 3–4)**: `FQMScheme.lean`, `SimpleFQM.lean`, `SimpleFQMHybrid.lean`, `SimpleFQMSabotage.lean`, `SimpleFQMLifting.lean`, `SimpleFQMSecurity.lean`
- **Full Construction (Section 5)**: `FullFQM.lean`, `FullFQMGame.lean`, `FullFQMExp.lean`, `FullFQMHybrids.lean`, `FullFQMCircuit.lean`, `FullFQMCPA.lean`, `FullFQMDistBase.lean`, `FullFQMDist.lean`, `FullFQMDistSab.lean`, `FullFQMPair.lean`, `FullFQMSecurity.lean`
- **Joint Non-Vacuity Witnesses & Barrel Export**: `Witnesses.lean`, `Papers/arxiv_2110_09733.lean`

## Coverage of Paper Statements

Every definition, lemma, and theorem in `main.tex` (35 core items) is formalized in `namespace Papers.arxiv_2110_09733`:

| Paper Item | Location (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Def. `def:vars` (Main variables `λ, N, C, m, n, t`) | L235–247 | `SimpleParams` | `GoodKeys.lean` |
| Def. (FQM scheme `Setup, Franchise, Mint, Ver`) | L250–268 | `FQMScheme` | `FQMScheme.lean` |
| Def. `def:correctness` (FQM correctness) | L272–279 | `FQMScheme.IsCorrect` | `FQMScheme.lean` |
| Def. `def:security_count` (Counterfeiting security) | L283–306 | `FQMScheme.counterfeitWinProb`, `SimpleCounterfeitAdv`, `FullCounterfeitAdv` | `FQMScheme.lean`, `SimpleFQM.lean`, `FullFQMGame.lean` |
| Def. `def:security_sab` (Sabotage security) | L310–324 | `FQMScheme.sabotageWinProb`, `SimpleSabotageAdv`, `FullSabotageAdv` | `FQMScheme.lean`, `SimpleFQM.lean`, `FullFQMGame.lean` |
| Thm. (Simple FQM correctness) | L384–396 | `simpleFQM`, `simpleFQM_correct` | `SimpleFQM.lean` |
| Thm. `thm:simple_security` (Simple counterfeiting security) | L398–489 | `thm_simple_security` | `SimpleFQMSecurity.lean` |
| Def. (Adversary indices/subspaces `I_adv, J_adv, V_adv, W_adv`) | L411–417 | `advIdxI`, `advIdxJ`, `advSubspaceV`, `advSubspaceW` | `Stabilizer.lean` |
| Lem. `thm:hybrid_indist` (`h0 ↔ h1` indistinguishability) | L430–433, 727–735 | `lemma_hybrid_indist`, `lemma_hybrid_indist_sabotage` | `SimpleFQMHybrid.lean`, `SimpleFQMSabotage.lean` |
| Lem. `thm:h2_h3` (`h1 → h2` reduction to `[AC12]`) | L436–472 | `lemma_h2_h3` | `SimpleFQMSecurity.lean` |
| Lem. `thm:h3` (Negligible cloning in `h2`) | L474–487 | `ac12_theorem25_poly_negl`, `lemma_h2_h3` | `AaronsonChristiano.lean`, `SimpleFQMSecurity.lean` |
| Thm. (`[AC12]`, Theorem 25) | L480–482 | `ac12_theorem25`, `ac12_theorem25_prob_bound`, `ac12_theorem25_poly_negl` | `AaronsonChristiano.lean` |
| Thm. `thm:simple_security_sabotage` (Simple sabotage security) | L491–504 | `thm_simple_security_sabotage` | `SimpleFQMSabotage.lean` |
| Lem. (`[AC12]`, Lemma 21) | L498–500 | `ac12_lemma21_no_sabotage`, `simpleSabH1WinProb_eq_zero` | `AaronsonChristiano.lean`, `SimpleFQM.lean` |
| Def. (`[KL14]`, Def. 12.1: Signature scheme & EUF-CMA) | L510–520 | `SignatureSchemeFQM`, `EUFCMAForger`, `eufCmaGame`, `eufCmaWinProb` | `FullFQM.lean` |
| Def. (`[KL14]`, Def. 3.7: Secret-key encryption & CPA) | L523–533 | `SymEncSchemeFQM`, `CPAAdversary`, `cpaGame`, `cpaAdvantage` | `FullFQM.lean` |
| Thm. `thm:correctness` (Full FQM correctness) | L617–624 | `fullFQM`, `fullFQM_correct` | `FullFQM.lean` |
| Thm. `thm:counterfeiting` (Full counterfeiting & sabotage security) | L626–669 | `fullFQM_counterfeiting_reduction`, `fullFQM_sabotage_reduction`, `fullFQM_secure_counterfeiting`, `fullFQM_secure_sabotage` | `FullFQMSecurity.lean` |
| Lem. (`h3 → h4` multi-banknote reduction) | L658–666 | `lemma_h3_h4` | `FullFQMSecurity.lean` |
| Def. (Stabilizer group `ℳ(A)`) | L676–682 | `stabilizerGroup` | `Stabilizer.lean` |
| Def. (Action `M(msk)` on master secret keys) | L684–687 | `applyMatrix` | `Stabilizer.lean` |
| Def. (Franchised verification oracle `O_Fran[msk]`) | L693–699 | `oFran` | `DistinguishingGame.lean` |
| Def. (Full verification oracle `O_Full[A]`) | L701–707 | `oFull` | `DistinguishingGame.lean` |
| Def. (Distinguishing game advantage) | L710–717 | `distProbFull`, `distProbFran`, `distAdv` | `DistinguishingGame.lean` |
| Thm. `thm:dist_adv` (Negligible distinguishing advantage) | L719–724 | `thm_dist_adv` | `DistinguishingGame.lean` |
| Def. `def:adversary_method` (Oracle partition `(X, Y)`) | L739–742 | `OraclePartition` | `DistinguishingGame.lean` |
| Def. `def:approx_compute` (Approximate computation) | L746–749 | `ApproxComputes` | `DistinguishingGame.lean` |
| Def. (Disagreement bounds `u, u'`) | L751–757 | `DiffUpperBounds` | `DistinguishingGame.lean` |
| Thm. `thm:adv_method` (`[Amb00]`, Thm. 2) | L759–762 | `thm_adv_method` | `DistinguishingGame.lean` |
| Def. (Good `msk`, repaired; see Formalization Notes) | L770–776 | `IsGoodLiteral`, `IsGood`, `lemma_f_literal_counterexample` | `Stabilizer.lean` |
| Lem. `thm:good` (Overwhelming goodness probability) | L778–810 | `lemma_good_prob_bound`, `lemma_good_overwhelming` | `GoodKeys.lean` |
| Lem. `thm:f` (Stabilizer random-orthogonality bound) | L812–839 | `lemma_f_V`, `lemma_f_W` | `LemmaF.lean` |
| Lem. `thm:query_bound` (`2^{Ω(t)}` query lower bound) | L842–860 | `lemma_query_bound` | `DistinguishingGame.lean` |
| Lem. `thm:worst_case_adv` (Worst-case advantage bound) | L862–890 | `lemma_worst_case_adv` | `DistinguishingGame.lean` |
| Lem. `thm:avg_case_adv` (Average-case advantage bound) | L892–897 | `lemma_avg_case_adv` | `DistinguishingGame.lean` |

## Upstream Reuse

The formalization directly builds on upstream `Mathlib`, `Cslib`, and `CslibFrontier` declarations:
- `Cslib.BitString.innerProduct`, `Cslib.BitString.orthogonal` (binary inner products and orthogonal complements over `ℤ₂ⁿ`);
- `Cslib.Quantum.ValueState`, `Cslib.Quantum.valueOracle`, `Cslib.Quantum.runValue`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.norm_runValue`, `Cslib.Quantum.norm_runValue_sub_le`, `Cslib.Quantum.norm_sq_valueOracle_sub_le`, `Cslib.Quantum.one_sub_mul_sum_le_of_sq_le_value`, `Cslib.Quantum.valueWeightedProgress_zero_sub_le`, `Cslib.Quantum.norm_inner_sq_add_sq_measureProb_sub_le_one`, `Cslib.Quantum.norm_inner_le_two_mul_sqrt_of_measureProb` (quantum query model and Ambainis/BBBV adversary infrastructure);
- `Cslib.Crypto.Negligible`, `Cslib.Crypto.Game`, `Cslib.Crypto.Game.succProbability`, `Cslib.Crypto.Game.advantage`, `Cslib.Crypto.negligible_geometric`, `Cslib.PolynomiallyBounded`, `Cslib.Probability.PMF.pi`, `CslibFrontier.Probability.PMF.Uniform.uniformOfFintype`, `CslibFrontier.Probability.PMF.Uniform.uniformOfFinset`, `CslibFrontier.Crypto.Negligible.Basic`, and `CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure`.

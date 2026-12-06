module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Mingji Xia,
   "Parameterizing the Permanent: Hardness for $K_8$-minor-free graphs", arXiv:2108.12879,
   https://arxiv.org/abs/2108.12879. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12879.Defs
public import Papers.arxiv_2108_12879.HadwigerBound
public import Papers.arxiv_2108_12879.RingBlowupReduction
public import Papers.arxiv_2108_12879.ThreeRegular
public import Papers.arxiv_2108_12879.WeightRemoval

/-!
# Main Hardness Theorems (Theorem 11 and Theorem 1)

Assembles the complete chain of reductions and structural bounds from Curticapean–Xia
(`arXiv:2108.12879`):

* **Theorem 11 (`thm_hardBlowups`)**: Counting perfect matchings (`#PerfMatch`) in unweighted
  ring blowups is `#P`-hard under polynomial-time counting Turing reductions, combining Theorem 2
  (`thm_countingPerfectMatchings_threeRegular_metric`), Lemma 9 (`lemma_ringBlowup`), and Lemma 10
  (`lemma_removeWeights`).
* **Theorem 1 (`thm_main`)**: Counting perfect matchings (`#PerfMatch`) in unweighted
  $K_8$-minor-free graphs is `#P`-hard under polynomial-time counting Turing reductions, combining
  Theorem 11 (`thm_hardBlowups`) with the Hadwiger bound `ringBlowup_not_isMinor_K8`.
-/

public section

namespace Papers.arxiv_2108_12879

open Cslib.Complexity

/-- **Theorem 11** (`thm: hard-blowups`): counting perfect matchings in unweighted ring blowups is
`#P`-hard under polynomial-time counting Turing reductions. -/
theorem thm_hardBlowups :
    CountingTuringHard encRingBlowupGraph (fun G ↦ perfMatchTable G.1) :=
  sharpPMetricHard_trans_countingTuring
    (thm_countingPerfectMatchings_threeRegular_metric.trans lemma_ringBlowup)
    lemma_removeWeights

/-- **Theorem 1** (`thm: main`): counting perfect matchings in unweighted $K_8$-minor-free graphs
is `#P`-hard under polynomial-time counting Turing reductions. -/
theorem thm_main :
    CountingTuringHard encK8MinorFreeGraph (fun G ↦ perfMatchTable G.1) := by
  intro α encA f hf
  obtain ⟨prog, hprog, hspec⟩ := thm_hardBlowups encA f hf
  refine ⟨prog, hprog, fun O hO ↦ hspec O fun G i ↦ ?_⟩
  exact hO ⟨G.1, ringBlowup_not_isMinor_K8 _ G.2⟩ i

end Papers.arxiv_2108_12879

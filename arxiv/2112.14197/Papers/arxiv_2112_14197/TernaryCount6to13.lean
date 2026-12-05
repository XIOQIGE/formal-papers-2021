module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Long twins in random words", arXiv:2112.14197, https://arxiv.org/abs/2112.14197.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14197.TernaryMaskDP

/-!
# Ternary Length 6 to 13 Exact DP Evaluations

Kernel verification of `evalAllChunks s (s / 2) 64` for ternary word lengths `s = 6..13`.
-/

public section

namespace Papers.arxiv_2112_14197

/-- Exact kernel evaluations of `evalAllChunks s (s / 2) 64` for `s = 6, ..., 12`. -/
theorem evalAllChunks_6_to_12 :
    evalAllChunks 6 3 64 = (93, 687, 729, 729) ∧
    evalAllChunks 7 3 64 = (1095, 2181, 2187, 2187) ∧
    evalAllChunks 8 4 64 = (621, 5739, 6561, 6561) ∧
    evalAllChunks 9 4 64 = (8385, 19395, 19683, 19683) ∧
    evalAllChunks 10 5 64 = (4425, 48201, 59007, 59049) ∧
    evalAllChunks 11 5 64 = (65823, 171855, 177147, 177147) ∧
    evalAllChunks 12 6 64 = (32703, 406341, 530091, 531441) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Exact kernel evaluation of `evalAllChunks 13 6 64`. -/
theorem evalAllChunks_13 :
    evalAllChunks 13 6 64 = (526107, 1518351, 1594161, 1594323) := by
  decide +kernel

end Papers.arxiv_2112_14197

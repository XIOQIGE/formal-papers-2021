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
# Ternary Length-14 Right-Half Chunk 3 Evaluation

Kernel verification of `evalRightChunk 14 7 61 3`.
-/

public section

namespace Papers.arxiv_2112_14197

/-- Exact kernel evaluation of right-half chunk `3` for ternary words of length `14`
(`base = 7`, `chunkSz = 61`). -/
theorem evalRightChunk_14_3 :
    evalRightChunk 14 7 61 3 = (21126, 359466, 527529, 531441) := by
  decide +kernel

end Papers.arxiv_2112_14197

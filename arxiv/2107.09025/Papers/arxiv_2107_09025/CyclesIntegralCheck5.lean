module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "The spum and sum-diameter of
   graphs: Labelings of sum graphs", arXiv:2107.09025, https://arxiv.org/abs/2107.09025, DOI:
   https://doi.org/10.1016/j.disc.2022.112806. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09025.CyclesIntegralEngine

/-!
# Kernel Verification Slice 5 for $\mathrm{ispum}(C_{12}) = 25$ (`r = 24, z = 12, lo`)
-/

@[expose] public section

namespace Papers.arxiv_2107_09025

/-- Exhaustive check ruling out `r = 24, z = 12, 13 ≤ v1 < 16` for `C_12`. -/
theorem cycle12_check_r24_z12a : cycle12CheckV1Range 24 12 13 3 = false := by decide +kernel

/-- Exhaustive check ruling out `r = 24, z = 12, 16 ≤ v1 < 19` for `C_12`. -/
theorem cycle12_check_r24_z12b : cycle12CheckV1Range 24 12 16 3 = false := by decide +kernel

end Papers.arxiv_2107_09025

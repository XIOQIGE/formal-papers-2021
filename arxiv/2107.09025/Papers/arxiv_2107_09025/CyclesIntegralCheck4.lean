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
# Kernel Verification Slice 4 for $\mathrm{ispum}(C_{12}) = 25$ (`r = 23, 14 ≤ z < 22`)
-/

@[expose] public section

namespace Papers.arxiv_2107_09025

/-- Exhaustive check ruling out `r = 23, 14 ≤ z < 17` for `C_12`. -/
theorem cycle12_check_r23a : cycle12CheckZRange 23 14 3 = false := by decide +kernel

/-- Exhaustive check ruling out `r = 23, 17 ≤ z < 22` for `C_12`. -/
theorem cycle12_check_r23b : cycle12CheckZRange 23 17 5 = false := by decide +kernel

end Papers.arxiv_2107_09025

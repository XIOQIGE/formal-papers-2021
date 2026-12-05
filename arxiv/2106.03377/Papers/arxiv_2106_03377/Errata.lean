module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Dimitrov, "On the Skew-Symmetric
   Binary Sequences and the Merit Factor Problem", arXiv:2106.03377 (v1),
   https://arxiv.org/abs/2106.03377. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2106_03377.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Compiled-Source Discrepancy Counterexamples for arXiv:2106.03377v1

Explicit counterexamples on genuine skew-symmetric binary sequences for each compiled-source
discrepancy in `bare_jrnl.tex`:

1. `Papers.arxiv_2106_03377.theorem1_property5_mainlobe_counterexample`: Theorem 1 Property V
   (`bare_jrnl.tex:155`) omits the upper bound `r ≤ n - 1`, failing at the mainlobe index `r = n`.
2. `Papers.arxiv_2106_03377.theorem2_even_index_counterexample`: Theorem 2 (`bare_jrnl.tex:384`)
   omits the restriction that the summation index `r` is odd, failing at even `r`.
3. `Papers.arxiv_2106_03377.algorithm2_sigma_factor_counterexample`: the proof of Theorem 2
   (`bare_jrnl.tex:507, 516, 524-525`) and Algorithm 2 (`bare_jrnl.tex:615`) insert an extra
   `σ = (-1)^(l - q)` factor in the `r = 2 * q + 1` branch (`δ_6`).
4. `Papers.arxiv_2106_03377.intro_even_lag_autocorrelation_counterexample`: the Introduction prose
   (`bare_jrnl.tex:87`) states that even-indexed autocorrelations vanish, whereas odd-indexed
   autocorrelations vanish.
-/

namespace Papers.arxiv_2106_03377

public section

/-- Counterexample to Property V of Theorem 1 (`bare_jrnl.tex:155`) when `r = n` (the mainlobe
index) is not excluded: for `l = 1`, `n = 3`, `q = 0 < 1`, `r = 3`, and the skew-symmetric binary
sequence `L = ![1, 1, -1]`, all stated hypotheses `Odd 3`, `3 ≥ 3 - 0`, and `0 ≠ 3 - 0 - 1` hold,
and `S^0_3 - S_3 = 0`, whereas the right-hand side of Property V evaluates to `-8 ≠ 0`. -/
theorem theorem1_property5_mainlobe_counterexample :
    ∃ L : Fin 3 → ℤ,
      IsBinarySeq L ∧
      IsSkewSymmetric 1 L ∧
      Odd 3 ∧
      3 ≥ 3 - 0 ∧
      (0 : ℕ) ≠ 3 - 0 - 1 ∧
      sidelobeOneBased (flipPair 1 0 L) 3 - sidelobeOneBased L 3 = 0 ∧
      -2 * L ⟨2, by omega⟩ * L ⟨2, by omega⟩ -
        2 * L ⟨0, by omega⟩ * L ⟨0, by omega⟩ -
        2 * L ⟨0, by omega⟩ * L ⟨0, by omega⟩ -
        2 * L ⟨2, by omega⟩ * L ⟨2, by omega⟩ = -8 ∧
      (0 : ℤ) ≠ -8 := by
  refine ⟨![1, 1, -1], ?_, ?_, ⟨1, rfl⟩, by omega, by omega, ?_, ?_, by decide⟩
  · intro i
    fin_cases i <;> simp
  · intro i hi
    interval_cases i <;> simp
  · decide
  · decide

/-- Counterexample to the unguarded sum notation in Theorem 2 (`bare_jrnl.tex:384`) when `r` is
not restricted to odd indices: for `l = 2`, `n = 5`, `q = 0 < 2`, the even index `r = 2` lies in
`[q + 1, n - q - 1] = [1, 4]` with `r ≠ 2 * q + 1`, and for the skew-symmetric binary sequence
`L = ![1, 1, 1, -1, 1]`, `(S^0_2)^2 - (S_2)^2 = 0`, whereas the first-sum integrand
`16 + σ * κ * ε_1` evaluates to `16 ≠ 0`. -/
theorem theorem2_even_index_counterexample :
    ∃ L : Fin 5 → ℤ,
      IsBinarySeq L ∧
      IsSkewSymmetric 2 L ∧
      sidelobeOneBased (flipPair 2 0 L) 2 ^ 2 - sidelobeOneBased L 2 ^ 2 = 0 ∧
      16 + (-1 : ℤ) ^ (2 - 0) * (-8 * sidelobeOneBased L 2 * L ⟨0, by omega⟩) *
        L ⟨2 - 0 - 1, by omega⟩ = 16 ∧
      (0 : ℤ) ≠ 16 := by
  refine ⟨![1, 1, 1, -1, 1], ?_, ?_, ?_, ?_, by decide⟩
  · intro i
    fin_cases i <;> simp
  · intro i hi
    interval_cases i <;> simp
  · decide
  · decide

/-- Counterexample to the spurious `σ = (-1)^(l - q)` factor in the `r = 2 * q + 1` branch of the
proof of Theorem 2 (`bare_jrnl.tex:507, 516, 524-525`) and Algorithm 2 (`bare_jrnl.tex:615`): for
`l = 3`, `n = 7`, `q = 2 < 3`, and the skew-symmetric binary sequence
`L = ![1, 1, 1, 1, -1, 1, -1]`, the true energy difference `energy (flipPair 3 2 L) - energy L` is
`0`, whereas summing the printed branches over odd `r ∈ (q, n - 1)` (`r = 3` and
`r = 5 = 2 * q + 1`) yields `48 ≠ 0`. -/
theorem algorithm2_sigma_factor_counterexample :
    ∃ L : Fin 7 → ℤ,
      IsBinarySeq L ∧
      IsSkewSymmetric 3 L ∧
      energy (flipPair 3 2 L) - energy L = 0 ∧
      (16 + (-8 * sidelobeOneBased L 3 * L ⟨2, by omega⟩) * (-1 : ℤ) ^ (3 - 2) *
          L ⟨3 - 2 - 1, by omega⟩) +
        (16 + (-8 * sidelobeOneBased L 5 * L ⟨2, by omega⟩) * (-1 : ℤ) ^ (3 - 2) *
          L ⟨2 + 5 - 7, by omega⟩) = 48 ∧
      (0 : ℤ) ≠ 48 := by
  refine ⟨![1, 1, 1, 1, -1, 1, -1], ?_, ?_, ?_, ?_, by decide⟩
  · intro i
    fin_cases i <;> simp
  · intro i hi
    interval_cases i <;> simp
  · decide
  · decide

/-- Counterexample to the Introduction prose statement (`bare_jrnl.tex:87`) claiming that all
even-indexed aperiodic autocorrelations `C_u` of a skew-symmetric binary sequence vanish: for
`l = 2`, `n = 5`, and the skew-symmetric binary sequence `L = ![1, 1, 1, -1, 1]`, `Even 2` holds
yet `C_2(L) = 1 ≠ 0`, while the odd-indexed autocorrelations `C_1(L)` and `C_3(L)` vanish. -/
theorem intro_even_lag_autocorrelation_counterexample :
    ∃ L : Fin 5 → ℤ,
      IsBinarySeq L ∧
      IsSkewSymmetric 2 L ∧
      Even 2 ∧
      aperiodicAutoCorr L 2 = 1 ∧
      (1 : ℤ) ≠ 0 ∧
      aperiodicAutoCorr L 1 = 0 ∧
      aperiodicAutoCorr L 3 = 0 := by
  refine ⟨![1, 1, 1, -1, 1], ?_, ?_, ⟨1, rfl⟩, ?_, by decide, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · intro i hi
    interval_cases i <;> simp
  · decide
  · decide
  · decide

end

end Papers.arxiv_2106_03377

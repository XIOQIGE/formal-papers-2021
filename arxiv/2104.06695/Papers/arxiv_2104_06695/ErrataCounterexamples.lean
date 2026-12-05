module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Geth and James Foster,
   "Improving Optimal Power Flow Relaxations Using 3-Cycle Second-Order Cone Constraints",
   arXiv:2104.06695 (UnbalancedSDPSOC.tex), https://arxiv.org/abs/2104.06695.
   Original paper copyright (c) 2021 Frederik Geth and James Foster, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2104_06695.ThreeCycleSOC
public import Papers.arxiv_2104_06695.KVLAndRankOne

/-!
# Source Discrepancy Counterexamples (`arXiv:2104.06695`)

This module provides compiling, positive-semidefinite counterexamples witnessing two statement
discrepancies in the compiled LaTeX source `UnbalancedSDPSOC.tex` of Geth and Foster
(`arXiv:2104.06695`), accompanying `## Formalization Notes` in
`Papers/arxiv_2104_06695/README.md`:

1. **Permuted real-value 3-cycle KVL equations** (Section 4.1, lines 528–531,
   `\eqref{eq_cycle_a_real}`–`\eqref{eq_cycle_b_imag}`): on the genuine rank-1 positive
   semidefinite lifted voltage matrix `M = voltageOuter3 ![1, i, 1 + i]` (which satisfies every
   standing assumption of Sections 3 and 4), all four printed real-value permuted KVL equations on
   lines 528–531 fail, whereas the repaired equations `kvl3RePivot0`, `kvl3ImPivot0`,
   `kvl3RePivot1`, and `kvl3ImPivot1` in `Papers.arxiv_2104_06695` hold.
2. **Cross-reference typo in Section 4.2** (line 556): substituting `r = 1, θ = 0` into
   `\eqref{eq_kk_aa_relax}` (pivot bus 1) is inequivalent to `\eqref{eq_kk_re_cc}` (pivot bus 3,
   lines 558–559) even on a positive-semidefinite matrix with positive diagonals, whereas
   substituting `r = 1, θ ∈ {0, π/2}` into `\eqref{eq_kk_cc_relax}` yields `\eqref{eq_kk_re_cc}`
   and `\eqref{eq_kk_im_cc}` identically.

## Main declarations

- `Papers.arxiv_2104_06695.errataVoltageWitness`: concrete 3-bus voltage vector
  `![1, I, 1 + I]`.
- `Papers.arxiv_2104_06695.errataVoltageWitness_posSemidef_and_rank_one`: proves the lifted
  matrix is PSD of rank 1.
- `Papers.arxiv_2104_06695.errata_cycle_a_real_counterexample`: refutes printed
  `\eqref{eq_cycle_a_real}` (line 528).
- `Papers.arxiv_2104_06695.errata_cycle_a_imag_counterexample`: refutes printed line 529.
- `Papers.arxiv_2104_06695.errata_cycle_b_real_counterexample`: refutes printed line 530.
- `Papers.arxiv_2104_06695.errata_cycle_b_imag_counterexample`: refutes printed
  `\eqref{eq_cycle_b_imag}` (line 531).
- `Papers.arxiv_2104_06695.errata_section42_crossref_counterexample`: PSD counterexample showing
  `\eqref{eq_kk_aa_relax}` at `r = 1, θ = 0` is inequivalent to `\eqref{eq_kk_re_cc}`.

## Source correspondence

- `UnbalancedSDPSOC.tex`, lines 528–531 (`\eqref{eq_cycle_a_real}`–`\eqref{eq_cycle_b_imag}`) and
  line 556; documented under `## Formalization Notes` in `Papers/arxiv_2104_06695/README.md`.
-/

public section

namespace Papers.arxiv_2104_06695

open Matrix
open scoped Matrix ComplexConjugate ComplexOrder

section PermutedKVLCounterexamples

/-- Concrete 3-bus complex voltage vector `![1, i, 1 + i]` generating a rank-1 positive
semidefinite lifted voltage matrix. -/
@[expose] def errataVoltageWitness : Fin 3 → ℂ := ![1, Complex.I, 1 + Complex.I]

lemma errataVoltageWitness_def :
    errataVoltageWitness = ![1, Complex.I, 1 + Complex.I] := rfl

/-- The lifted matrix `voltageOuter3 errataVoltageWitness` is PSD and has rank 1. -/
theorem errataVoltageWitness_posSemidef_and_rank_one :
    (voltageOuter3 errataVoltageWitness).PosSemidef ∧
      (voltageOuter3 errataVoltageWitness).rank = 1 := by
  refine ⟨posSemidef_voltageOuter3 _, rank_voltageOuter3_eq_one ?_⟩
  intro h0
  have h1 : errataVoltageWitness 0 = 0 := congrFun h0 0
  simp [errataVoltageWitness_def] at h1

/-- Counterexample showing `W₁₂.re * W₁₃.re - W₁₂.im * W₁₃.im ≠ W₁₁.re * W₂₃.im` on the rank-1
PSD matrix `M = voltageOuter3 ![1, i, 1 + i]` (`-1 ≠ 1`), while `kvl3RePivot0 M` holds. -/
theorem errata_cycle_a_real_counterexample :
    let M := voltageOuter3 errataVoltageWitness
    M.PosSemidef ∧ M.rank = 1 ∧
      (M 0 1).re * (M 0 2).re - (M 0 1).im * (M 0 2).im ≠ (M 0 0).re * (M 1 2).im ∧
      kvl3RePivot0 M := by
  intro M
  have ⟨hpsd, hrk⟩ := errataVoltageWitness_posSemidef_and_rank_one
  refine ⟨hpsd, hrk, ?_, (kvl3ComplexPivot0_iff M).mp (kvl3_of_voltageOuter3 _).1 |>.1⟩
  simp [M, voltageOuter3_apply, errataVoltageWitness_def]
  norm_num

/-- Counterexample showing `W₁₂.re * W₁₃.im + W₁₂.im * W₁₃.re ≠ W₁₁.re * W₂₃.im` on the rank-1
PSD matrix `M = voltageOuter3 ![1, i, 1 + i]` (`-1 ≠ 1`), while `kvl3ImPivot0 M` holds. -/
theorem errata_cycle_a_imag_counterexample :
    let M := voltageOuter3 errataVoltageWitness
    M.PosSemidef ∧ M.rank = 1 ∧
      (M 0 1).re * (M 0 2).im + (M 0 1).im * (M 0 2).re ≠ (M 0 0).re * (M 1 2).im ∧
      kvl3ImPivot0 M := by
  intro M
  have ⟨hpsd, hrk⟩ := errataVoltageWitness_posSemidef_and_rank_one
  refine ⟨hpsd, hrk, ?_, (kvl3ComplexPivot0_iff M).mp (kvl3_of_voltageOuter3 _).1 |>.2⟩
  simp [M, voltageOuter3_apply, errataVoltageWitness_def]
  norm_num

/-- Counterexample showing `W₁₂.re * W₂₃.re + W₁₂.im * W₂₃.im ≠ W₂₂.re * W₁₃.re` on the rank-1
PSD matrix `M = voltageOuter3 ![1, i, 1 + i]` (`-1 ≠ 1`), while `kvl3RePivot1 M` holds. -/
theorem errata_cycle_b_real_counterexample :
    let M := voltageOuter3 errataVoltageWitness
    M.PosSemidef ∧ M.rank = 1 ∧
      (M 0 1).re * (M 1 2).re + (M 0 1).im * (M 1 2).im ≠ (M 1 1).re * (M 0 2).re ∧
      kvl3RePivot1 M := by
  intro M
  have ⟨hpsd, hrk⟩ := errataVoltageWitness_posSemidef_and_rank_one
  refine ⟨hpsd, hrk, ?_, (kvl3ComplexPivot1_iff M).mp (kvl3_of_voltageOuter3 _).2.1 |>.1⟩
  simp [M, voltageOuter3_apply, errataVoltageWitness_def]
  norm_num

/-- Counterexample showing `W₁₂.re * W₂₃.im + W₁₂.im * W₂₃.re ≠ -(W₂₂.re * W₁₃.im)` on the
rank-1 PSD matrix `M = voltageOuter3 ![1, i, 1 + i]` (`-1 ≠ 1`), while `kvl3ImPivot1 M` holds. -/
theorem errata_cycle_b_imag_counterexample :
    let M := voltageOuter3 errataVoltageWitness
    M.PosSemidef ∧ M.rank = 1 ∧
      (M 0 1).re * (M 1 2).im + (M 0 1).im * (M 1 2).re ≠ -((M 1 1).re * (M 0 2).im) ∧
      kvl3ImPivot1 M := by
  intro M
  have ⟨hpsd, hrk⟩ := errataVoltageWitness_posSemidef_and_rank_one
  refine ⟨hpsd, hrk, ?_, (kvl3ComplexPivot1_iff M).mp (kvl3_of_voltageOuter3 _).2.1 |>.2⟩
  simp [M, voltageOuter3_apply, errataVoltageWitness_def]
  norm_num

end PermutedKVLCounterexamples

section CrossRefCounterexample

/-- Positive-semidefinite counterexample showing that `kimSocPivot0Eq M 1 0` is inequivalent to
`kimSocPivot2Eq M 1 0`: on `M = voltageOuter3 ![1, 1, -1] + voltageOuter3 ![1, -1, 1]`,
`M.PosSemidef` and `∀ i, 0 < (M i i).re` hold, `kimSocPivot0Eq M 1 0` holds (`0 = 0`), while
`kimSocPivot2Eq M 1 0` fails (`4 ≠ 8`). -/
theorem errata_section42_crossref_counterexample :
    ∃ M : Matrix (Fin 3) (Fin 3) ℂ,
      M.PosSemidef ∧ (∀ i, 0 < (M i i).re) ∧
        kimSocPivot0Eq M 1 0 ∧ ¬ kimSocPivot2Eq M 1 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℂ :=
    voltageOuter3 ![1, 1, -1] + voltageOuter3 ![1, -1, 1]
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · exact (posSemidef_voltageOuter3 _).add (posSemidef_voltageOuter3 _)
  · intro i
    fin_cases i <;> simp [M, voltageOuter3_apply]
  · simp [kimSocPivot0Eq_def, frobFormPivot0_def, M, voltageOuter3_apply]
    norm_num
  · simp [kimSocPivot2Eq_def, frobFormPivot2_def, M, voltageOuter3_apply]
    norm_num

end CrossRefCounterexample

end Papers.arxiv_2104_06695
